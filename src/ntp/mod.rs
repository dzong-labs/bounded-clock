mod exchange;
mod leap;
mod packet;
mod schedule;
mod select;

use std::{
    future::Future,
    sync::atomic::{AtomicU64, Ordering},
    thread,
};

use parking_lot::Mutex;

use self::{
    exchange::{Reply, query, query_nts},
    leap::{leap_at, spanned},
    schedule::Schedule,
    select::{MIN_ANSWERS, Vote, vote},
};
#[cfg(test)]
use crate::wall::Sample;
use crate::{
    Clock, ClockError, ClockFault, ClockStatus, Moment, OsTime, Reading, Servers, TimeSource,
    nts::Association,
    refresher,
    servers::Server,
    status::Faults,
    wall::{self, Sampled, Synced, Taken},
};
pub(crate) use exchange::share;
pub use leap::Leap;
pub(crate) use packet::PACKET;
#[cfg(fuzzing)]
pub use packet::fuzz_answer;

#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct SyncReport {
    pub falsetickers: Vec<String>,
    pub unanswered: Vec<String>,
    pub kissed: Vec<(String, [u8; 4])>,
    pub denied: Vec<String>,
    pub overridden: Vec<String>,
    pub leaps: Vec<Leap>,
}

#[derive(Debug)]
pub struct NtpClock<T = OsTime> {
    servers: Servers,
    peers: Mutex<Vec<Peer>>,
    last: Mutex<SyncReport>,
    sampled: Sampled<T>,
    faults: Faults,
    failed_syncs: AtomicU64,
}

impl NtpClock {
    pub fn prime(servers: Servers) -> Result<Self, ClockError> {
        Self::prime_with(servers, OsTime)
    }
}

impl<T: TimeSource> NtpClock<T> {
    pub fn prime_with(servers: Servers, time: T) -> Result<Self, ClockError> {
        let mut peers: Vec<Peer> = servers.list.iter().map(|_| Peer::default()).collect();
        let (synced, report) = sync(&servers, &mut peers, &time);
        let sampled = Sampled::taking(synced?, time)?;
        Ok(Self {
            servers,
            peers: Mutex::new(peers),
            last: Mutex::new(report),
            sampled,
            faults: Faults::default(),
            failed_syncs: AtomicU64::new(0),
        })
    }

    pub fn resync(&self) -> Result<(), ClockError> {
        let mut peers = self.peers.lock();
        let (synced, report) = sync(&self.servers, &mut peers, self.sampled.time());
        *self.last.lock() = report;
        let synced = match synced {
            Ok(synced) => synced,
            Err(failed) => {
                self.failed_syncs.fetch_add(1, Ordering::Relaxed);
                if let ClockError::Fault(fault) = failed {
                    self.faults.record(Err(fault))?;
                }
                return Err(failed);
            }
        };
        let stored = self.sampled.take(synced);
        if stored == Err(ClockFault::Unsynchronized) {
            self.failed_syncs.fetch_add(1, Ordering::Relaxed);
        }
        Ok(self.faults.record(stored)?)
    }

    pub fn status(&self) -> ClockStatus {
        let reading = self.sampled.peek();
        ClockStatus {
            width: reading.ok().map(Reading::width),
            fault: reading.err(),
            faults: self.faults.counts(),
            since_sample: self.sampled.since_newest(),
            failed_syncs: self.failed_syncs.load(Ordering::Relaxed),
            last_sync: self.last_sync(),
            drift: self.sampled.drift(),
        }
    }

    pub fn last_sync(&self) -> SyncReport {
        self.last.lock().clone()
    }

    #[cfg(test)]
    fn holding(servers: Servers, sample: Sample, time: T) -> Self {
        let peers = servers.list.iter().map(|_| Peer::default()).collect();
        Self {
            servers,
            peers: Mutex::new(peers),
            last: Mutex::new(SyncReport::default()),
            sampled: Sampled::new(sample, time),
            faults: Faults::default(),
            failed_syncs: AtomicU64::new(0),
        }
    }
}

impl<T: TimeSource> Clock for NtpClock<T> {
    fn now(&self) -> Result<Reading, ClockFault> {
        self.faults.record(self.sampled.now())
    }

    fn wait(&self, reading: Reading) -> impl Future<Output = Result<(), ClockFault>> + Send {
        wall::wait(self, reading)
    }
}

#[derive(Debug, Default)]
struct Peer {
    schedule: Schedule,
    association: Option<Association>,
}

struct Asked<'s> {
    server: &'s Server,
    peer: &'s mut Peer,
}

fn sync(
    servers: &Servers,
    peers: &mut [Peer],
    time: &impl TimeSource,
) -> (Result<Synced, ClockError>, SyncReport) {
    let now = time.monotonic();
    let mut report = SyncReport::default();
    let mut asked = Vec::new();
    let mut held = Vec::new();
    for (server, peer) in servers.list.iter().zip(peers.iter_mut()) {
        let entry = Asked { server, peer };
        let schedule = &entry.peer.schedule;
        match (schedule.askable(now), schedule.permanent) {
            (true, _) => asked.push(entry),
            (false, false) => held.push((schedule.held_until, entry)),
            (false, true) => {}
        }
    }
    let needed = MIN_ANSWERS.saturating_sub(asked.len());
    held.sort_by_key(|&(until, _)| until);
    for (_, entry) in held.into_iter().take(needed) {
        report.overridden.push(entry.server.name.clone());
        asked.push(entry);
    }
    let associations = asked
        .iter_mut()
        .map(|entry| {
            entry.peer.schedule.asked(now);
            entry.peer.association.take()
        })
        .collect();
    let answered = query_all(&asked, associations, time);
    let mut replies = Vec::new();
    for (entry, (reply, association)) in asked.iter_mut().zip(answered) {
        entry.peer.association = association;
        replies.push(reply);
    }
    let at = time.moment();
    let synced = agree(&mut asked, replies, now, at, &mut report);
    for (server, peer) in servers.list.iter().zip(peers.iter()) {
        let name = &server.name;
        if peer.schedule.denied {
            report.denied.push(name.clone());
        }
    }
    (synced, report)
}

fn query_all(
    asked: &[Asked],
    associations: Vec<Option<Association>>,
    time: &impl TimeSource,
) -> Vec<(Reply, Option<Association>)> {
    thread::scope(|scope| {
        let queries: Vec<_> = asked
            .iter()
            .zip(associations)
            .map(|(&Asked { server, .. }, association)| {
                scope.spawn(move || {
                    if let Some(tls) = &server.tls {
                        query_nts(server, tls, association, time)
                    } else {
                        (query(server, time), None)
                    }
                })
            })
            .collect();
        queries
            .into_iter()
            .map(|query| {
                query.join().unwrap_or_else(|panic| {
                    let failed = ClockError::Panicked {
                        what: "a query",
                        message: refresher::panic_message(panic),
                    };
                    (Reply::unauthenticated(Err(failed)), None)
                })
            })
            .collect()
    })
}

fn agree(
    asked: &mut [Asked],
    replies: Vec<Reply>,
    now: u64,
    stamped: Moment,
    report: &mut SyncReport,
) -> Result<Synced, ClockError> {
    let mut names = Vec::new();
    let mut answers = Vec::new();
    let mut error = ClockError::NoServers;
    for (entry, reply) in asked.iter_mut().zip(replies) {
        let name = entry.server.name.clone();
        let schedule = &mut entry.peer.schedule;
        match reply.result {
            Ok(answer) => {
                schedule.answered(reply.authenticated);
                names.push(name);
                answers.push(answer.aged(stamped).map(|sample| (answer, sample)));
            }
            Err(ClockError::Kiss(code)) => {
                schedule.kissed(code, now, reply.authenticated);
                report.kissed.push((name, code));
                error = ClockError::Kiss(code);
            }
            Err(failed) => {
                report.unanswered.push(name);
                error = failed;
            }
        }
    }
    // Dropping only the answers that fault could take honest ones out of the
    // majority.
    let answers = answers.into_iter().collect::<Result<Vec<_>, _>>()?;
    if answers.is_empty() {
        return Err(error);
    }
    let announced: Vec<_> = answers
        .iter()
        .map(|&(answer, sample)| (sample, answer.leap))
        .collect();
    let Vote {
        sample,
        truetickers,
        leaps,
    } = vote(&announced)?;
    for (name, trueticker) in names.into_iter().zip(truetickers) {
        if !trueticker {
            report.falsetickers.push(name);
        }
    }
    let spanned = spanned(&answers, stamped);
    let leap = leap_at(&leaps, spanned.earliest);
    report.leaps = leaps;
    Ok(Synced {
        taken: Taken {
            sample,
            at: stamped,
        },
        spanned,
        leap,
    })
}

#[cfg(test)]
mod fixtures {
    use super::packet::to_ntp;
    use super::{Asked, PACKET, Peer, Reply, SyncReport, agree};
    use crate::{ClockError, Moment, Servers, wall::SECOND, wall::Synced};

    pub(super) type TestResult<T = ()> = Result<T, Box<dyn std::error::Error + Send + Sync>>;

    pub(super) const NOW: u64 = 1_791_417_600_000_000_000;

    pub(super) const MONTH_END: u64 = 1_798_761_600 * SECOND;

    pub(super) fn agreed(
        replies: Vec<Reply>,
        stamped: Moment,
    ) -> (Result<Synced, ClockError>, SyncReport) {
        let names = ["a", "b", "c", "d"].into_iter().take(replies.len());
        let servers = Servers::new(names);
        let mut peers: Vec<Peer> = servers.list.iter().map(|_| Peer::default()).collect();
        let mut asked: Vec<_> = servers
            .list
            .iter()
            .zip(&mut peers)
            .map(|(server, peer)| Asked { server, peer })
            .collect();
        let mut report = SyncReport::default();
        let synced = agree(&mut asked, replies, 0, stamped, &mut report);
        (synced, report)
    }

    pub(super) fn reply(origin: u64, receive: u64, transmit: u64) -> [u8; PACKET] {
        let mut packet = [0; PACKET];
        packet[0] = 0x24;
        packet[1] = 2;
        packet[3] = (-20i8).to_be_bytes()[0];
        packet[4..8].copy_from_slice(&0x0000_8000u32.to_be_bytes());
        packet[8..12].copy_from_slice(&0x0001_0000u32.to_be_bytes());
        packet[24..32].copy_from_slice(&to_ntp(origin).to_be_bytes());
        packet[32..40].copy_from_slice(&to_ntp(receive).to_be_bytes());
        packet[40..48].copy_from_slice(&to_ntp(transmit).to_be_bytes());
        packet
    }

    pub(super) fn moment(wall: u64, monotonic: u64, uncertainty: u64) -> Moment {
        Moment {
            wall,
            monotonic,
            unslewed: monotonic,
            uncertainty,
            suspended_at_most: 0,
            suspended_at_least: 0,
        }
    }
}

#[cfg(test)]
mod tests {
    use std::{io, net::SocketAddr, sync::Arc, time::Duration};

    use super::packet::Answer;
    use super::*;
    use crate::{
        Arrival, ManualTime, Network,
        ntp::fixtures::{self, MONTH_END, NOW, TestResult, agreed, moment},
        wall::SECOND,
    };

    const BOUND: u64 = 10_000_000;
    const MS: u64 = 1_000_000;

    fn reply(offset: i64, sent: Moment) -> Reply {
        Reply {
            result: Ok(Answer {
                sample: Sample {
                    offset,
                    bound: BOUND,
                },
                leap: None,
                at: sent,
            }),
            authenticated: false,
        }
    }

    #[test]
    fn servers_vote_on_their_answers_moved_to_one_moment() -> TestResult {
        let wall = 50_000_000_000;
        // The system and monotonic clocks, slewed, count 950 ms of a second.
        let stamped = Moment {
            unslewed: SECOND,
            ..moment(wall + 950 * MS, 950 * MS, 0)
        };
        let replies = vec![
            reply(0, moment(wall, 0, 0)),
            reply(0, moment(wall, 0, 0)),
            reply(50 * MS as i64, stamped),
        ];
        let (sample, report) = agreed(replies, stamped);
        assert!(report.falsetickers.is_empty(), "{report:?}");
        assert_eq!(sample?.taken.sample.offset, 50 * MS as i64);
        Ok(())
    }

    #[test]
    fn one_answer_over_a_pause_fails_the_sync_and_every_reply_is_still_noted() {
        let wall = 50_000_000_000;
        let kiss = Reply {
            result: Err(ClockError::Kiss(*b"RATE")),
            authenticated: false,
        };
        let replies = vec![
            reply(0, moment(wall, 0, 0)),
            reply(0, moment(wall + 50 * MS, 0, 0)),
            kiss,
        ];
        let (sample, report) = agreed(replies, moment(wall + 50 * MS, 0, 0));
        assert!(
            matches!(
                sample,
                Err(ClockError::Fault(ClockFault::Jumped { by })) if by == 50 * MS as i64
            ),
            "{sample:?}"
        );
        assert_eq!(report.kissed, [("c".to_owned(), *b"RATE")]);
    }

    #[test]
    fn a_reading_holds_actual_time_at_the_bound_edge_on_a_clock_500_ppm_slow() -> TestResult {
        let slow = |actual: u64| Duration::from_nanos(actual * 9_995 / 10_000);
        let time = Arc::new(ManualTime::new(NOW));
        let sent = time.moment();
        time.advance(slow(4_000_000));
        let at = time.moment();
        let replies = (0..3).map(|_| reply(-(BOUND as i64), sent)).collect();
        let sampled = Sampled::taking(agreed(replies, at).0?, time.clone())?;
        time.advance(slow(64_000_000_000));
        let reading = sampled.now()?;
        let now = NOW + 64_004_000_000;
        assert!(
            reading.earliest.0 <= now && now <= reading.latest.0,
            "{reading:?} {now}"
        );
        Ok(())
    }

    const SUSPENDS: [(u64, u64); 3] = [
        (5 * SECOND, 0),
        (600 * SECOND, 30 * MS),
        (8 * 3600 * SECOND, 1_440 * MS),
    ];

    const ASLEEP_AT: u64 = 10 * SECOND + 900 * MS;

    // Linux v6.12 kernel/time/timekeeping.c on x86, where
    // read_persistent_clock64 is the CMOS RTC in whole seconds
    // (arch/x86/kernel/rtc.c:56-80,108-111). Returns the sleep added to
    // CLOCK_REALTIME and CLOCK_BOOTTIME alike (1817-1835).
    fn suspend_and_resume(
        xtime: u64,
        persistent_at_suspend: u64,
        persistent_at_resume: u64,
    ) -> u64 {
        let second = SECOND.cast_signed();
        let mut suspend_time = persistent_at_suspend.cast_signed();
        // timekeeping_suspend, 2003-2023, on the first suspend: old_delta
        // is 0.
        let delta = xtime.cast_signed() - suspend_time;
        if delta.div_euclid(second).abs() < 2 {
            suspend_time += delta;
        }
        // timekeeping_resume, 1940-1947.
        u64::try_from(persistent_at_resume.cast_signed() - suspend_time).unwrap_or(0)
    }

    fn suspended(slept: u64, rtc_behind: u64) -> (u64, u64) {
        let xtime = NOW + ASLEEP_AT;
        let actual = xtime + slept;
        let whole = |at: u64| at - at % SECOND;
        let injected = suspend_and_resume(xtime, whole(xtime), whole(actual - rtc_behind));
        (injected, actual)
    }

    fn holds(reading: Reading, actual: u64) -> bool {
        reading.earliest.0 <= actual && actual <= reading.latest.0
    }

    const UNSYNCHRONIZED: Result<Reading, ClockFault> = Err(ClockFault::Unsynchronized);

    #[test]
    fn an_ntp_clock_faults_after_a_suspend_until_the_next_sync() -> TestResult {
        for (slept, rtc_behind) in SUSPENDS {
            let time = Arc::new(ManualTime::new(NOW));
            let sample = Sample {
                offset: 0,
                bound: 2 * MS,
            };
            let clock = NtpClock::holding(Servers::none(), sample, time.clone());
            // Enough of a window that the old samples would measure the
            // kernel's error as drift.
            time.advance(Duration::from_nanos(ASLEEP_AT));
            clock.sampled.add(sample)?;
            let (injected, actual) = suspended(slept, rtc_behind);
            time.suspend(Duration::from_nanos(injected));
            assert_eq!(clock.now(), UNSYNCHRONIZED);
            assert_eq!(clock.status().fault, Some(ClockFault::Unsynchronized));
            let offset = actual.cast_signed() - time.wall().cast_signed();
            clock.sampled.add(Sample {
                offset,
                bound: 2 * MS,
            })?;
            let reading = clock.now()?;
            assert!(holds(reading, actual), "{actual} {reading:?}");
        }
        Ok(())
    }

    struct Interrupted {
        time: Arc<ManualTime>,
        between: Duration,
        asleep_before: Mutex<Option<u32>>,
    }

    impl Interrupted {
        fn new(between: Duration) -> Arc<Self> {
            Arc::new(Self {
                time: Arc::new(ManualTime::new(NOW)),
                between,
                asleep_before: Mutex::new(None),
            })
        }

        fn interrupt(&self) -> &ManualTime {
            self.time.advance(self.between);
            let mut left = self.asleep_before.lock();
            if *left == Some(0) {
                self.time.suspend(Duration::from_micros(1));
            }
            *left = left.and_then(|reads| reads.checked_sub(1));
            &self.time
        }
    }

    impl TimeSource for Interrupted {
        fn wall(&self) -> u64 {
            self.interrupt().wall()
        }

        fn monotonic(&self) -> u64 {
            self.interrupt().monotonic()
        }

        fn unslewed(&self) -> u64 {
            self.interrupt().unslewed()
        }

        fn awake(&self) -> u64 {
            self.interrupt().awake()
        }
    }

    #[test]
    fn no_reading_after_a_suspend_is_served_wherever_in_a_reading_it_falls() -> TestResult {
        // The six reads of a moment.
        for read in 0..6 {
            let time = Interrupted::new(Duration::ZERO);
            let sample = Sample {
                offset: 0,
                bound: 10 * MS,
            };
            let clock = NtpClock::holding(Servers::none(), sample, time.clone());
            let actual = time.time.wall();
            *time.asleep_before.lock() = Some(read);
            // A reading served holds actual time before the suspend, as the
            // call began before it.
            if let Ok(reading) = clock.now() {
                assert!(holds(reading, actual), "{read} {reading:?}");
            }
            assert_eq!(clock.now(), UNSYNCHRONIZED, "{read}");
        }
        Ok(())
    }

    #[test]
    fn a_reading_preempted_between_every_clock_read_doesnt_fault() -> TestResult {
        let time = Interrupted::new(Duration::from_millis(10));
        let sample = Sample {
            offset: 0,
            bound: 100 * MS,
        };
        let clock = NtpClock::holding(Servers::none(), sample, time.clone());
        for _ in 0..3 {
            let before = time.time.wall();
            let reading = clock.now()?;
            // Of equally wide moments the first is kept, and its system clock
            // is read fourth.
            let actual = before + 40 * MS;
            assert!(holds(reading, actual), "{actual} {reading:?}");
        }
        Ok(())
    }

    struct Suspending(Arc<ManualTime>);

    impl Network for Suspending {
        fn datagram(&self, _: SocketAddr, request: &[u8]) -> io::Result<Vec<Arrival>> {
            self.0.suspend(Duration::from_millis(1));
            let sent = request.get(40..48).ok_or(io::ErrorKind::InvalidData)?;
            let mut packet = fixtures::reply(NOW, NOW, NOW);
            packet[24..32].copy_from_slice(sent);
            packet[32..40].copy_from_slice(sent);
            packet[40..48].copy_from_slice(sent);
            Ok(vec![(Duration::ZERO, Ok(packet.to_vec()))])
        }
    }

    #[test]
    fn an_exchange_over_a_suspend_is_no_sample() -> TestResult {
        assert!(crate::servers::tests::lookups_answer());
        let time = Arc::new(ManualTime::new(NOW));
        let servers = Servers::new(["192.0.2.1:123", "192.0.2.2:123", "192.0.2.3:123"])
            .on_network(Suspending(time.clone()));
        let faulted = |synced: Result<(), ClockError>| {
            matches!(synced, Err(ClockError::Fault(ClockFault::Unsynchronized)))
        };
        let primed = NtpClock::prime_with(servers.clone(), time.clone()).map(drop);
        assert!(faulted(primed));
        let sample = Sample {
            offset: 0,
            bound: 10 * MS,
        };
        let clock = NtpClock::holding(servers, sample, time);
        assert!(faulted(clock.resync()));
        let status = clock.status();
        assert_eq!((status.failed_syncs, status.faults.unsynchronized), (1, 1));
        assert_eq!(clock.now(), UNSYNCHRONIZED);
        Ok(())
    }

    #[cfg(not(target_os = "linux"))]
    #[test]
    fn cores_that_read_instant_apart_never_take_it_back_or_tell_a_suspend() -> TestResult {
        use crate::time::host::scripted;

        const APART: u64 = 9_100;
        // The sample's moment, then each reading's.
        let cores: [fn(usize) -> bool; 4] = [
            |_| false,
            |_| true,
            |read| read.is_multiple_of(2),
            |read| !read.is_multiple_of(2),
        ];
        for sampled_on in cores {
            for read_on in cores {
                for bound in [1_000, BOUND] {
                    // Awake, monotonic, unslewed, system, monotonic and awake.
                    let moment = |at: u64, ahead: fn(usize) -> bool| {
                        (0..6).map(move |read| {
                            let at = at + 100 * read as u64;
                            match read {
                                3 => NOW + at,
                                _ if ahead(read) => at + APART,
                                _ => at,
                            }
                        })
                    };
                    let mut reads: Vec<u64> = moment(0, sampled_on).collect();
                    let passed = [SECOND, SECOND + 1_000, 2 * SECOND];
                    reads.extend(passed.iter().flat_map(|&at| moment(at, read_on)));
                    reads.extend(moment(3 * SECOND, read_on));
                    let (ran, asked) = scripted(&reads, || {
                        let sample = Sample { offset: 0, bound };
                        let clock = NtpClock::holding(Servers::none(), sample, OsTime);
                        let mut earliest = crate::Nanos(0);
                        for at in passed {
                            let reading = clock.now()?;
                            let actual = NOW + at + 300;
                            let off = reading
                                .earliest
                                .0
                                .saturating_sub(actual)
                                .max(actual.saturating_sub(reading.latest.0));
                            assert!(off <= APART, "{off} {reading:?}");
                            assert!(bound < APART || off == 0, "{off} {reading:?}");
                            assert!(reading.earliest >= earliest, "{reading:?}");
                            earliest = reading.earliest;
                        }
                        let first = clock.sampled.time().moment();
                        assert!(first.monotonic >= 3 * SECOND - APART, "{first:?}");
                        TestResult::Ok(())
                    });
                    ran?;
                    assert_eq!(asked.len(), reads.len());
                }
            }
        }
        Ok(())
    }

    // Honest replies either side of an inserted leap, and a false one just
    // past the earlier. The vote's sample starts past the leap, so judged by
    // it the leap would clear while the sample repeats no second.
    #[test]
    fn a_false_answer_doesnt_clear_a_leap_the_honest_ones_straddle() -> TestResult {
        let sent = moment(MONTH_END - 5 * MS, 0, 0);
        let stored = moment(MONTH_END + 95 * MS, 100 * MS, 0);
        let lying = reply((BOUND + 9 * MS) as i64, sent);
        let replies = vec![reply(0, sent), reply(-(SECOND as i64), sent), lying];
        let Synced { taken, spanned, .. } = agreed(replies, stored).0?;
        let voted = taken.earliest();
        assert!(voted.0 - 100 * MS >= MONTH_END, "{voted:?}");
        assert!(spanned.earliest.0 < MONTH_END, "{spanned:?}");
        assert!(spanned.latest.0 >= MONTH_END - SECOND, "{spanned:?}");
        Ok(())
    }
}

// G13.
#[cfg(test)]
mod fault_on_detection {
    use std::{sync::Arc, time::Duration};

    use proptest::{prelude::*, test_runner::RngSeed};

    use super::*;
    use crate::{
        ManualTime, Nanos,
        ntp::fixtures::NOW,
        wall::{LeapSecond, SECOND},
    };

    const MS: u64 = 1_000_000;

    const SAMPLE: Sample = Sample {
        offset: 0,
        bound: 2 * MS,
    };

    #[derive(Clone, Copy, Debug)]
    enum State {
        Suspended(u64),
        Stepped(i64),
        Drifted(i64),
        TooWide(u64),
        PastALeap(u64),
        Regressed(u64),
    }

    type Held = Arc<NtpClock<Arc<ManualTime>>>;

    fn states() -> impl Strategy<Value = [State; 6]> {
        let ms = MS as i64;
        let either = |range: std::ops::Range<i64>| (range, any::<bool>());
        (
            SECOND..3_600 * SECOND,
            either(11 * ms..1_000 * ms),
            either(20 * ms..400 * ms),
            2_000 * SECOND..100_000 * SECOND,
            11 * SECOND..100 * SECOND,
            10 * MS..900 * MS,
        )
            .prop_map(|(slept, step, off, idle, past, behind)| {
                let signed = |(by, back): (i64, bool)| if back { -by } else { by };
                [
                    State::Suspended(slept),
                    State::Stepped(signed(step)),
                    State::Drifted(signed(off)),
                    State::TooWide(idle),
                    State::PastALeap(past),
                    State::Regressed(behind),
                ]
            })
    }

    fn sync(
        clock: &NtpClock<Arc<ManualTime>>,
        sample: Sample,
        leap: Option<LeapSecond>,
    ) -> Result<(), ClockFault> {
        let taken = Taken {
            sample,
            at: clock.sampled.time().moment(),
        };
        clock.sampled.take(Synced {
            taken,
            spanned: taken.spanned(),
            leap,
        })
    }

    fn enter(state: State, clock: &Held, time: &ManualTime) -> Result<ClockFault, TestCaseError> {
        Ok(match state {
            State::Suspended(slept) => {
                time.suspend(Duration::from_nanos(slept));
                ClockFault::Unsynchronized
            }
            State::Stepped(by) => {
                time.step(by);
                ClockFault::Jumped { by }
            }
            State::Drifted(offset) => {
                time.advance(Duration::from_secs(1));
                let off = Sample { offset, ..SAMPLE };
                prop_assert_eq!(sync(clock, off, None), Err(ClockFault::Drifted));
                ClockFault::Drifted
            }
            State::TooWide(idle) => {
                time.advance(Duration::from_nanos(idle));
                ClockFault::Unsynchronized
            }
            State::PastALeap(past) => {
                let leap = LeapSecond::of_kinds(NOW + 10 * SECOND, &[Leap::Insert]);
                prop_assert_eq!(sync(clock, SAMPLE, leap), Ok(()));
                time.advance(Duration::from_nanos(past));
                ClockFault::Unsynchronized
            }
            State::Regressed(behind) => {
                let offset = -(behind.cast_signed());
                let off = Sample { offset, ..SAMPLE };
                prop_assert_eq!(sync(clock, off, None), Err(ClockFault::Drifted));
                ClockFault::Regressed { by: behind }
            }
        })
    }

    fn recover(state: State, clock: &Held, time: &ManualTime) -> Result<(), TestCaseError> {
        match state {
            State::Suspended(_) | State::TooWide(_) | State::PastALeap(_) => {
                prop_assert_eq!(sync(clock, SAMPLE, None), Ok(()));
            }
            State::Stepped(by) => time.step(-by),
            // The sample from before the change leaves a full window.
            State::Drifted(offset) => {
                for _ in 0..8 {
                    time.advance(Duration::from_secs(1));
                    let _ = sync(clock, Sample { offset, ..SAMPLE }, None);
                }
            }
            State::Regressed(behind) => time.advance(Duration::from_nanos(behind + 10 * MS)),
        }
        Ok(())
    }

    async fn faults(state: State) -> Result<(), TestCaseError> {
        let time = Arc::new(ManualTime::new(NOW));
        let clock = Arc::new(NtpClock::holding(Servers::none(), SAMPLE, time.clone()));
        let reading = clock
            .now()
            .map_err(|fault| TestCaseError::fail(fault.to_string()))?;
        let waiting = clock.clone();
        let pending = tokio::spawn(async move { waiting.wait(reading).await });
        tokio::task::yield_now().await;
        prop_assert!(!pending.is_finished());

        let fault = enter(state, &clock, &time)?;
        prop_assert_eq!(clock.now(), Err(fault), "{:?}", state);
        prop_assert!(clock.resync().is_err());
        prop_assert_eq!(clock.now(), Err(fault), "{:?}", state);
        prop_assert_eq!(clock.status().fault, Some(fault), "{:?}", state);
        prop_assert_eq!(clock.wait(reading).await, Err(fault), "{:?}", state);
        let passed = Reading {
            earliest: Nanos(0),
            latest: Nanos(0),
        };
        prop_assert_eq!(clock.wait(passed).await, Err(fault), "{:?}", state);
        let resolved = pending
            .await
            .map_err(|failed| TestCaseError::fail(failed.to_string()))?;
        prop_assert_eq!(resolved, Err(fault), "{:?}", state);

        recover(state, &clock, &time)?;
        prop_assert!(clock.now().is_ok(), "{:?} {:?}", state, clock.now());
        Ok(())
    }

    proptest! {
        #![proptest_config(ProptestConfig {
            rng_seed: RngSeed::Fixed(20_261_227),
            max_shrink_iters: 256,
            ..ProptestConfig::default()
        })]

        #[test]
        fn a_clock_in_any_fault_state_gives_no_reading_and_ends_its_waits(states in states()) {
            let runtime = tokio::runtime::Builder::new_current_thread()
                .enable_time()
                .start_paused(true)
                .build()?;
            for state in states {
                runtime.block_on(faults(state))?;
            }
        }
    }
}

// Clocks synced around a leap second by the steps `NtpClock` takes, over
// answers made to order: each reading holds actual time, `earliest` never
// steps back, and no later reading of either clock ends short of a moment one
// has passed.
#[cfg(test)]
mod across_a_leap {
    use std::{sync::Arc, time::Duration};

    use proptest::{collection::vec, prelude::*};

    use super::fixtures::{MONTH_END, agreed};
    use super::packet::Answer;
    use super::*;
    use crate::{ManualTime, Nanos, wall::SECOND};

    const MS: u64 = 1_000_000;

    fn config() -> ProptestConfig {
        ProptestConfig {
            max_shrink_iters: 64,
            ..crate::seeded()
        }
    }

    #[derive(Clone, Copy, Debug)]
    struct Replying {
        // Sent this long after the sync began.
        after: u64,
        bound: u64,
        // Where in its bound the server is, or how far off for a false one.
        error: i64,
    }

    #[derive(Clone, Debug)]
    struct Syncing {
        // Since the last sync ended.
        gap: u64,
        stored_after: u64,
        honest: [Replying; 3],
        false_one: Option<Replying>,
    }

    fn replying(error: std::ops::Range<i64>) -> impl Strategy<Value = Replying> {
        let after = prop_oneof![4 => 0..5 * MS, 1 => 0..3 * SECOND];
        (after, MS..20 * MS, error).prop_map(|(after, bound, error)| Replying {
            after,
            bound,
            error,
        })
    }

    fn syncing() -> impl Strategy<Value = Syncing> {
        let honest = || replying(-1_000_000..1_000_000);
        let gap = prop_oneof![0..50 * MS, 0..3 * SECOND, 0..20 * SECOND];
        let stored_after = prop_oneof![0..10 * MS, 0..2 * SECOND];
        let false_one = proptest::option::of(replying(-2_000_000_000..2_000_000_000));
        (gap, stored_after, [honest(), honest(), honest()], false_one).prop_map(
            |(gap, stored_after, honest, false_one)| Syncing {
                gap,
                stored_after,
                honest,
                false_one,
            },
        )
    }

    // Actual time runs from `from` with the unslewed clock, and moves by a
    // second once it reaches `leaps_at`.
    struct World {
        time: Arc<ManualTime>,
        from: u64,
        leap: Leap,
        // Whether the system clock moves with the leap.
        follows: bool,
        followed: bool,
    }

    impl World {
        fn leaps_at(&self) -> u64 {
            match self.leap {
                Leap::Insert => MONTH_END,
                Leap::Delete => MONTH_END - SECOND,
            }
        }

        fn step(&self) -> i64 {
            match self.leap {
                Leap::Insert => -(SECOND as i64),
                Leap::Delete => SECOND as i64,
            }
        }

        fn unleapt(&self) -> u64 {
            self.from + self.time.unslewed()
        }

        fn leapt(&self) -> bool {
            self.unleapt() >= self.leaps_at()
        }

        fn actual(&self) -> u64 {
            let unleapt = self.unleapt();
            if self.leapt() {
                unleapt.wrapping_add_signed(self.step())
            } else {
                unleapt
            }
        }

        fn pass(&mut self, by: u64) {
            self.time.advance(Duration::from_nanos(by));
            if self.follows && self.leapt() && !self.followed {
                self.followed = true;
                self.time.step(self.step());
            }
        }

        fn sync(&mut self, syncing: &Syncing) -> Result<Synced, ClockError> {
            let mut order: Vec<_> = syncing.honest.iter().map(|&reply| (reply, true)).collect();
            order.extend(syncing.false_one.map(|reply| (reply, false)));
            order.sort_by_key(|(reply, _)| reply.after);
            let mut passed = 0;
            let mut replies = Vec::new();
            for (reply, honest) in order {
                self.pass(reply.after - passed);
                passed = reply.after;
                let at = self.time.moment();
                let error = if honest {
                    reply.error * reply.bound as i64 / 1_000_000
                } else {
                    reply.error
                };
                let announced = !self.leapt() && MONTH_END - self.unleapt() <= 86_400 * SECOND;
                replies.push(super::Reply {
                    result: Ok(Answer {
                        sample: Sample {
                            offset: self.actual() as i64 - at.wall as i64 + error,
                            bound: reply.bound,
                        },
                        leap: announced.then_some(self.leap),
                        at,
                    }),
                    authenticated: false,
                });
            }
            self.pass(syncing.stored_after);
            agreed(replies, self.time.moment()).0
        }
    }

    #[derive(Default)]
    struct Clocked {
        sampled: Option<Sampled<Arc<ManualTime>>>,
        earliest: Nanos,
    }

    impl Clocked {
        fn take(&mut self, world: &mut World, syncing: &Syncing) -> bool {
            let Ok(synced) = world.sync(syncing) else {
                return false;
            };
            match &self.sampled {
                Some(sampled) => sampled.take(synced) != Err(ClockFault::Unsynchronized),
                None => {
                    self.sampled = Sampled::taking(synced, world.time.clone()).ok();
                    self.sampled.is_some()
                }
            }
        }
    }

    // `passed` is the latest moment either clock has certainly passed.
    fn check(clock: &mut Clocked, world: &World, passed: &mut Nanos) -> Result<(), TestCaseError> {
        let Some(Ok(reading)) = clock.sampled.as_ref().map(Sampled::now) else {
            return Ok(());
        };
        let actual = Nanos(world.actual());
        prop_assert!(
            reading.earliest <= actual && actual <= reading.latest,
            "G2: {actual:?} not in {reading:?}"
        );
        prop_assert!(reading.earliest >= clock.earliest, "G7: {reading:?}");
        prop_assert!(reading.latest > *passed, "G11: {passed:?} {reading:?}");
        clock.earliest = reading.earliest;
        *passed = (*passed).max(Nanos(reading.earliest.0 - 1));
        Ok(())
    }

    proptest! {
        #![proptest_config(config())]

        #[test]
        fn readings_around_a_leap_keep_their_promises(
            leap in prop_oneof![Just(Leap::Insert), Just(Leap::Delete)],
            follows in any::<bool>(),
            before in 8 * SECOND..60 * SECOND,
            syncs in [vec(syncing(), 1..12), vec(syncing(), 1..12)],
            reads in vec(prop_oneof![0..5 * MS, 0..2 * SECOND], 4),
        ) {
            let from = MONTH_END - before;
            let time = Arc::new(ManualTime::new(from));
            let mut world = World { time, from, leap, follows, followed: false };
            let mut clocks: [Clocked; 2] = Default::default();
            let mut passed = Nanos(0);
            let quiet = Syncing {
                gap: 0,
                stored_after: MS,
                honest: [Replying { after: 0, bound: MS, error: 0 }; 3],
                false_one: None,
            };
            for clock in &mut clocks {
                prop_assert!(clock.take(&mut world, &quiet));
            }
            let [first, second] = syncs;
            let rounds = first.len().max(second.len());
            for round in 0..rounds {
                for (clock, syncs) in clocks.iter_mut().zip([&first, &second]) {
                    let Some(syncing) = syncs.get(round) else { continue };
                    for &read in &reads {
                        world.pass(read);
                        check(clock, &world, &mut passed)?;
                    }
                    world.pass(syncing.gap);
                    check(clock, &world, &mut passed)?;
                    clock.take(&mut world, syncing);
                    check(clock, &world, &mut passed)?;
                }
            }
            // Past the leap, a sync brings each clock back.
            let past = (MONTH_END + 3 * SECOND).saturating_sub(world.unleapt());
            world.pass(past);
            for clock in &mut clocks {
                prop_assert!(clock.take(&mut world, &quiet));
                let sampled = clock.sampled.as_ref().ok_or_else(|| TestCaseError::fail("built"))?;
                // A first sync after the leap may disagree with what's left.
                if sampled.now().is_err() {
                    clock.take(&mut world, &quiet);
                }
                let reading = clock.sampled.as_ref().map(Sampled::now);
                prop_assert!(matches!(reading, Some(Ok(_))), "{reading:?}");
                check(clock, &world, &mut passed)?;
            }
        }
    }
}
