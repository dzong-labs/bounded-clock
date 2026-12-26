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
    wall::{self, Sample, Sampled, Taken, Unfloored},
};
pub(crate) use exchange::{connected, share};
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
        let Ok((taken, leap)) = synced else {
            self.failed_syncs.fetch_add(1, Ordering::Relaxed);
            return synced.map(|_| ());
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

    #[cfg_attr(not(target_os = "linux"), allow(dead_code))]
    pub(crate) fn unfloored(&self) -> Unfloored {
        self.sampled.unfloored()
    }

    #[cfg_attr(not(target_os = "linux"), allow(dead_code))]
    pub(crate) fn faults(&self) -> &Faults {
        &self.faults
    }

    #[cfg_attr(not(target_os = "linux"), allow(dead_code))]
    pub(crate) fn time(&self) -> &T {
        self.sampled.time()
    }

    #[cfg(test)]
    pub(crate) fn holding(servers: Servers, sample: Sample, time: T) -> Self {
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

    #[cfg(test)]
    pub(crate) fn sampled(&self) -> &Sampled<T> {
        &self.sampled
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
    let asked_at = time.moment();
    let answered = query_all(&asked, associations, time);
    let mut replies = Vec::new();
    for (entry, (reply, association)) in asked.iter_mut().zip(answered) {
        entry.peer.association = association;
        replies.push(reply);
    }
    let at = time.moment();
    let mut sample =
        agree(&mut asked, replies, now, at, &mut report).map(|sample| Taken { sample, at });
    // A round trip over a suspend is counted no better than the suspend.
    if asked_at.suspended_before(at) {
        sample = sample.and(Err(ClockFault::Unsynchronized.into()));
    }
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
                answers.push((answer.aged(stamped), answer.leap));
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
    use std::{sync::Arc, time::Duration};

    use super::packet::Answer;
    use super::*;
    use crate::{
        ManualTime,
        ntp::fixtures::{NOW, TestResult, moment},
    };

    const BOUND: u64 = 10_000_000;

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
        let ms = 1_000_000;
        let wall = 50_000_000_000;
        let replies = vec![
            reply(0, moment(wall, 0, 0)),
            reply(0, moment(wall, 0, 0)),
            reply(-50 * ms as i64, moment(wall + 50 * ms, 0, 0)),
        ];
        let (sample, report) = agreed(replies, moment(wall + 50 * ms, 0, 0));
        assert!(report.falsetickers.is_empty(), "{report:?}");
        assert_eq!(sample?.offset, -50 * ms as i64);
        Ok(())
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

    #[cfg(not(target_os = "linux"))]
    #[test]
    fn cores_that_read_instant_apart_never_take_it_back_or_tell_a_suspend() -> TestResult {
        use crate::time::host::scripted;

        const APART: u64 = 9_100;
        const SECOND: u64 = 1_000_000_000;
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
                        let first = clock.sampled().unfloored().at;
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
