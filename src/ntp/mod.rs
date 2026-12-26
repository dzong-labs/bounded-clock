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
    leap::leap_at,
    schedule::Schedule,
    select::{MIN_ANSWERS, Vote, vote},
};
use crate::{
    Clock, ClockError, ClockFault, ClockStatus, Moment, Nanos, OsTime, Reading, Servers,
    TimeSource,
    nts::Association,
    refresher,
    servers::Server,
    status::Faults,
    wall::{self, Sample, Sampled, Taken},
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
        let (taken, report) = sync(&servers, &mut peers, &time);
        let taken = taken?;
        let leap = leap_at(&report.leaps, taken);
        Ok(Self {
            servers,
            peers: Mutex::new(peers),
            last: Mutex::new(report),
            sampled: Sampled::taking(taken, leap, time),
            faults: Faults::default(),
            failed_syncs: AtomicU64::new(0),
        })
    }

    pub fn resync(&self) -> Result<(), ClockError> {
        let mut peers = self.peers.lock();
        let (taken, report) = sync(&self.servers, &mut peers, self.sampled.time());
        let synced = taken.map(|taken| (taken, leap_at(&report.leaps, taken)));
        *self.last.lock() = report;
        let (taken, leap) = match synced {
            Ok(synced) => synced,
            Err(failed) => {
                self.failed_syncs.fetch_add(1, Ordering::Relaxed);
                if let ClockError::Fault(fault) = failed {
                    self.faults.record(Err(fault))?;
                }
                return Err(failed);
            }
        };
        Ok(self.faults.record(self.sampled.take(taken, leap))?)
    }

    pub fn status(&self) -> ClockStatus {
        ClockStatus {
            since_sample: Some(self.sampled.since_newest()),
            failed_syncs: self.failed_syncs.load(Ordering::Relaxed),
            last_sync: Some(self.last_sync()),
            drift: Some(self.sampled.drift()),
            ..ClockStatus::of(self.sampled.peek(), self.faults.counts())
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

    fn wait(&self, until: Nanos) -> impl Future<Output = Result<(), ClockFault>> + Send {
        wall::wait(self, until)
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
) -> (Result<Taken, ClockError>, SyncReport) {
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
    let sample =
        agree(&mut asked, replies, now, at, &mut report).map(|sample| Taken { sample, at });
    for (server, peer) in servers.list.iter().zip(peers.iter()) {
        let name = &server.name;
        if peer.schedule.denied {
            report.denied.push(name.clone());
        }
    }
    (sample, report)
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
) -> Result<Sample, ClockError> {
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
                answers.push(answer.aged(stamped).map(|sample| (sample, answer.leap)));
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
    let Vote {
        sample,
        truetickers,
        leaps,
    } = vote(&answers)?;
    for (name, trueticker) in names.into_iter().zip(truetickers) {
        if !trueticker {
            report.falsetickers.push(name);
        }
    }
    report.leaps = leaps;
    Ok(sample)
}

#[cfg(test)]
mod fixtures {
    use super::PACKET;
    use super::packet::to_ntp;
    use crate::Moment;

    pub(super) type TestResult<T = ()> = Result<T, Box<dyn std::error::Error + Send + Sync>>;

    pub(super) const NOW: u64 = 1_791_417_600_000_000_000;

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
    use std::{
        net::{SocketAddr, UdpSocket},
        sync::Arc,
        thread,
        time::Duration,
    };

    use super::packet::Answer;
    use super::*;
    use crate::{
        ManualTime,
        ntp::fixtures::{NOW, TestResult, moment},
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

    fn agreed(replies: Vec<Reply>, stamped: Moment) -> (Result<Sample, ClockError>, SyncReport) {
        let servers = Servers::new(["a", "b", "c"]);
        let mut peers: Vec<Peer> = (0..3).map(|_| Peer::default()).collect();
        let mut asked: Vec<_> = servers
            .list
            .iter()
            .zip(&mut peers)
            .map(|(server, peer)| Asked { server, peer })
            .collect();
        let mut report = SyncReport::default();
        let sample = agree(&mut asked, replies, 0, stamped, &mut report);
        (sample, report)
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
        assert_eq!(sample?.offset, 50 * MS as i64);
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
        let sample = agreed(replies, at).0?;
        let sampled = Sampled::taking(Taken { sample, at }, None, time.clone());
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
            clock.now()?;
        }
        Ok(())
    }

    fn server(before_reply: impl Fn() + Send + 'static) -> TestResult<SocketAddr> {
        let socket = UdpSocket::bind("127.0.0.1:0")?;
        let address = socket.local_addr()?;
        thread::spawn(move || {
            let mut request = [0; 48];
            while let Ok((_, client)) = socket.recv_from(&mut request) {
                let mut reply = [0; 48];
                reply[0] = 0x24;
                reply[1] = 2;
                reply[3] = (-20i8).to_be_bytes()[0];
                let sent = &request[40..48];
                reply[24..32].copy_from_slice(sent);
                reply[32..40].copy_from_slice(sent);
                reply[40..48].copy_from_slice(sent);
                before_reply();
                if socket.send_to(&reply, client).is_err() {
                    return;
                }
            }
        });
        Ok(address)
    }

    #[test]
    fn an_exchange_over_a_suspend_is_no_sample() -> TestResult {
        let time = Arc::new(ManualTime::new(NOW));
        let suspending = || {
            let time = time.clone();
            server(move || time.suspend(Duration::from_millis(1)))
        };
        let servers = Servers::new([suspending()?, suspending()?, suspending()?])
            .answering_within(Duration::from_secs(4));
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
                    scripted(&reads, || {
                        let sample = Sample { offset: 0, bound };
                        let clock = NtpClock::holding(Servers::none(), sample, OsTime);
                        let mut earliest = Nanos(0);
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
                    })
                    .0?;
                }
            }
        }
        Ok(())
    }
}
