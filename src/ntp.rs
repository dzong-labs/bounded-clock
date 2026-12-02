//! An SNTP client, for when the platform reports no bound of its own.
//!
//! A sync asks every server at once. A reply gives the system clock's
//! offset from the server and a bound: half the round trip, plus half the
//! server's root delay, plus its root dispersion, which is RFC 5905's root
//! distance. The clock keeps the range where most servers agree, as
//! Marzullo's algorithm does. A server outside it is a falseticker. A sync
//! fails unless at least three servers answer and more than half of those
//! agree.

use std::{
    cell::{Cell, RefCell},
    future::Future,
    io,
    net::{Ipv4Addr, Ipv6Addr, SocketAddr, UdpSocket},
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    },
    thread,
    time::{Duration, Instant},
};

use parking_lot::Mutex;

use crate::{Clock, ClockFault, Nanos, Reading};
use rustls::ClientConfig;

use crate::{
    ClockError, ClockStatus, Moment, NtsError, OsTime, Servers, TimeSource,
    nts::{self, Association},
    refresher,
    servers::Lookups,
    status::Faults,
    wall::{self, Sample, Sampled, Taken},
};

/// Seconds from 1900, NTP's epoch, to 1970, the Unix epoch.
const UNIX_EPOCH_SECONDS: i128 = 2_208_988_800;
const NANOS: i128 = 1_000_000_000;
const PACKET: usize = 48;
const TIMEOUT: Duration = Duration::from_secs(1);

/// The fewest answers a sync takes. Fewer can't outvote a falseticker, so
/// the sync fails, and the window's bound grows until a sync succeeds.
const MIN_ANSWERS: usize = 3;

/// How often a server is asked at most, NTP's shortest standard poll,
/// 64 s, which a Kiss-o'-Death `RATE` doubles.
const MIN_POLL: u64 = 64_000_000_000;

/// The longest a Kiss-o'-Death holds a server off, 1024 s, chrony's default
/// maxpoll. Kisses aren't authenticated, so an attacker who sees our
/// requests can send them; a short hold stops one mattering soon after the
/// attack does.
const MAX_HOLD: u64 = 1_024_000_000_000;

/// The longest an authenticated `RATE`, sent over NTS, stretches a
/// server's poll, NTP's maximum, 2^17 s.
const MAX_POLL: u64 = 131_072_000_000_000;

/// The largest reply read: room for an NTS reply's cookies.
const REPLY: usize = 2048;

/// A leap second a server announces for the end of the month.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Leap {
    Insert,
    Delete,
}

const DAY: u64 = 86_400 * 1_000_000_000;

/// The end of the UTC month that `nanos` falls in, as nanoseconds since
/// the Unix epoch: when a leap second announced during the month falls.
///
/// By Howard Hinnant's civil_from_days and days_from_civil, which count
/// years from March, so February ends each and its leap day is last.
fn end_of_month(nanos: u64) -> u64 {
    let days = nanos / DAY + 719_468;
    let era = days / 146_097;
    let of_era = days % 146_097;
    let year_of_era = (of_era - of_era / 1_460 + of_era / 36_524 - of_era / 146_096) / 365;
    let of_year = of_era - (365 * year_of_era + year_of_era / 4 - year_of_era / 100);
    let month = (5 * of_year + 2) / 153;
    // The month after, months counted from March: February's is March of
    // the next year.
    let year = era * 400 + year_of_era;
    let (year, month) = if month == 11 {
        (year + 1, 0)
    } else {
        (year, month + 1)
    };
    let (era, year_of_era) = (year / 400, year % 400);
    let first = era * 146_097 + 365 * year_of_era + year_of_era / 4 - year_of_era / 100
        + (153 * month + 2) / 5;
    (first - 719_468) * DAY
}

/// What the last sync found, whether it succeeded or not.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct SyncReport {
    /// Servers that answered outside the majority's range.
    pub falsetickers: Vec<String>,
    /// Servers that didn't answer, or whose answer was refused.
    pub unanswered: Vec<String>,
    /// Servers that sent Kiss-o'-Death this sync, with its code.
    pub kissed: Vec<(String, [u8; 4])>,
    /// Servers held off by a `DENY` or `RSTR`, until they answer again.
    pub denied: Vec<String>,
    /// Servers asked although a Kiss-o'-Death held them, because honoring
    /// every hold would leave too few to sync.
    pub overridden: Vec<String>,
    /// A leap second announced by a server in the majority.
    pub leap: Option<Leap>,
}

/// When a server may next be asked, after a Kiss-o'-Death.
#[derive(Clone, Copy, Debug)]
struct Schedule {
    poll: u64,
    /// The monotonic time before which the server isn't asked.
    held_until: u64,
    /// `DENY` or `RSTR`: the server asked not to be asked again. It is
    /// held for [`MAX_HOLD`], and the flag clears when it answers.
    denied: bool,
    /// The `DENY` or `RSTR` came authenticated over NTS, so it is honored
    /// as written: the server is never asked again.
    permanent: bool,
}

impl Default for Schedule {
    fn default() -> Self {
        Self {
            poll: MIN_POLL,
            held_until: 0,
            denied: false,
            permanent: false,
        }
    }
}

impl Schedule {
    /// Notes that the server was asked at monotonic time `now`. A server
    /// whose poll a `RATE` raised is held off for that poll after every
    /// ask, not only after the kiss.
    fn asked(&mut self, now: u64) {
        if self.poll > MIN_POLL {
            self.held_until = now.saturating_add(self.poll);
        }
    }

    /// Takes in a Kiss-o'-Death sent at monotonic time `now`. One that NTS
    /// `authenticated` is honored as written; any other holds the server
    /// for at most [`MAX_HOLD`], since an attacker could have sent it.
    fn kissed(&mut self, code: [u8; 4], now: u64, authenticated: bool) {
        match &code {
            b"RATE" => {
                let longest = if authenticated { MAX_POLL } else { MAX_HOLD };
                self.poll = self.poll.saturating_mul(2).min(longest);
                self.asked(now);
            }
            b"DENY" | b"RSTR" => {
                self.denied = true;
                self.permanent = authenticated;
                self.held_until = if authenticated {
                    u64::MAX
                } else {
                    now.saturating_add(MAX_HOLD)
                };
            }
            _ => {}
        }
    }

    fn askable(&self, now: u64) -> bool {
        now >= self.held_until
    }

    /// Takes in an answer. One that wasn't `authenticated` halves a poll a
    /// `RATE` raised, back toward [`MIN_POLL`], so a spoofed `RATE` wears
    /// off; a poll an authenticated `RATE` raised stays.
    fn answered(&mut self, authenticated: bool) {
        self.denied = false;
        if !authenticated {
            self.poll = (self.poll / 2).max(MIN_POLL);
        }
    }
}

/// The system clock, corrected by the servers' offset, give or take their
/// bound. Syncing blocks on the network for up to a second, so an async
/// caller runs it on a blocking thread.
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
    /// Takes a first sample from `servers`, on the operating system's
    /// clocks.
    pub fn sync(servers: Servers) -> Result<Self, ClockError> {
        Self::sync_with(servers, OsTime)
    }
}

impl<T: TimeSource> NtpClock<T> {
    /// [`NtpClock::sync`], on the clocks `time` reads.
    pub fn sync_with(servers: Servers, time: T) -> Result<Self, ClockError> {
        let mut peers: Vec<Peer> = servers.names.iter().map(|_| Peer::default()).collect();
        let (taken, report) = sync(&servers, &mut peers, &time);
        let taken = taken?;
        let leap = leap_at(report.leap, taken);
        Ok(Self {
            servers,
            peers: Mutex::new(peers),
            last: Mutex::new(report),
            sampled: Sampled::taking(taken, leap, time),
            faults: Faults::default(),
            failed_syncs: AtomicU64::new(0),
        })
    }

    /// Takes a fresh sample into the window. When no server can be
    /// reached, the window stays as it was and its bounds keep growing.
    /// [`ClockFault::Drifted`] when the sample disagrees with the window,
    /// which the clock then replaces with the sample alone.
    pub fn resync(&self) -> Result<(), ClockError> {
        let mut peers = self.peers.lock();
        let (taken, report) = sync(&self.servers, &mut peers, self.sampled.time());
        let announced = report.leap;
        *self.last.lock() = report;
        let Ok(taken) = taken else {
            self.failed_syncs.fetch_add(1, Ordering::Relaxed);
            return taken.map(|_| ());
        };
        let leap = leap_at(announced, taken);
        Ok(self.faults.record(self.sampled.take(taken, leap))?)
    }

    /// The clock's state, read without counting a fault or touching the
    /// network.
    pub fn status(&self) -> ClockStatus {
        ClockStatus {
            since_sample: Some(self.sampled.since_newest()),
            failed_syncs: self.failed_syncs.load(Ordering::Relaxed),
            last_sync: Some(self.last_sync()),
            drift: Some(self.sampled.drift()),
            ..ClockStatus::of(self.sampled.now(), self.faults.counts())
        }
    }

    /// What the last sync found, whether it succeeded or not.
    pub fn last_sync(&self) -> SyncReport {
        self.last.lock().clone()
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

/// When a leap second the servers `announced` falls: the end of the
/// month true time is in, as `taken` measures it.
fn leap_at(announced: Option<Leap>, taken: Taken) -> Option<Nanos> {
    announced.map(|_| {
        let now = taken.at.wall.saturating_add_signed(taken.sample.offset);
        Nanos(end_of_month(now))
    })
}

/// A server's schedule, and its NTS association once it has one.
#[derive(Debug, Default)]
struct Peer {
    schedule: Schedule,
    association: Option<Association>,
}

/// A server's reply, and whether NTS authenticated it.
#[derive(Debug)]
struct Reply {
    result: Result<Answer, ClockError>,
    authenticated: bool,
}

impl Reply {
    fn unauthenticated(result: Result<Answer, ClockError>) -> Self {
        Self {
            result,
            authenticated: false,
        }
    }
}

/// Asks every server that may be asked, at once, and keeps the majority's
/// range. The report says what the sync found, even when it fails.
fn sync(
    servers: &Servers,
    peers: &mut [Peer],
    time: &impl TimeSource,
) -> (Result<Taken, ClockError>, SyncReport) {
    let now = time.monotonic();
    let mut report = SyncReport::default();
    let mut asked: Vec<usize> = (0..servers.names.len())
        .filter(|&at| peers[at].schedule.askable(now))
        .collect();
    // Too few left to sync: ask the held servers whose holds end soonest,
    // as many as quorum needs. That is still no more than NTP's 64 s poll.
    // A server that denied us over NTS stays denied.
    let needed = MIN_ANSWERS.saturating_sub(asked.len());
    let mut held: Vec<usize> = (0..servers.names.len())
        .filter(|at| !asked.contains(at) && !peers[*at].schedule.permanent)
        .collect();
    held.sort_by_key(|&at| (peers[at].schedule.held_until, at));
    for at in held.into_iter().take(needed) {
        report.overridden.push(servers.names[at].clone());
        asked.push(at);
    }
    for &at in &asked {
        peers[at].schedule.asked(now);
    }
    let associations = asked
        .iter()
        .map(|&at| peers[at].association.take())
        .collect();
    let mut replies = Vec::new();
    for (&at, (reply, association)) in
        asked
            .iter()
            .zip(query_all(servers, &asked, associations, time))
    {
        peers[at].association = association;
        replies.push(reply);
    }
    // Each answer was measured against the moment its request went out,
    // the slowest up to a key exchange's deadline ago: each moves to now.
    let at = time.moment();
    let sample = agree(servers, peers, &asked, replies, now, at, &mut report)
        .map(|sample| Taken { sample, at });
    for (name, peer) in servers.names.iter().zip(peers.iter()) {
        if peer.schedule.denied {
            report.denied.push(name.clone());
        }
    }
    (sample, report)
}

/// Queries the servers at `asked`, each on its own thread, giving back each
/// NTS server's association.
fn query_all(
    servers: &Servers,
    asked: &[usize],
    associations: Vec<Option<Association>>,
    time: &impl TimeSource,
) -> Vec<(Reply, Option<Association>)> {
    thread::scope(|scope| {
        let queries: Vec<_> = asked
            .iter()
            .zip(associations)
            .map(|(&at, association)| {
                let name = &servers.names[at];
                scope.spawn(move || {
                    if let Some(tls) = &servers.tls[at] {
                        query_nts(name, tls, association, servers, time)
                    } else {
                        let result = query(name, &servers.lookups, time);
                        (Reply::unauthenticated(result), None)
                    }
                })
            })
            .collect();
        // A query that panicked fails for its server alone, and that
        // server exchanges keys again at the next sync.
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

/// Sorts the replies into the report, moves each answer to moment
/// `stamped`, and keeps the majority's range there.
fn agree(
    servers: &Servers,
    peers: &mut [Peer],
    asked: &[usize],
    replies: Vec<Reply>,
    now: u64,
    stamped: Moment,
    report: &mut SyncReport,
) -> Result<Sample, ClockError> {
    let mut answers = Vec::new();
    let mut error = ClockError::NoServers;
    for (&at, reply) in asked.iter().zip(replies) {
        let name = servers.names[at].clone();
        match reply.result {
            Ok(answer) => {
                peers[at].schedule.answered(reply.authenticated);
                answers.push((name, answer.aged(stamped), answer.leap));
            }
            Err(ClockError::Kiss(code)) => {
                peers[at].schedule.kissed(code, now, reply.authenticated);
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
    if answers.len() < MIN_ANSWERS {
        return Err(ClockError::TooFewAnswers {
            answered: answers.len(),
        });
    }
    let ranges: Vec<_> = answers.iter().map(|(_, sample, _)| range(sample)).collect();
    let agreeing = majority(&ranges).ok_or(ClockError::Disagree)?;
    let mut samples = Vec::new();
    for (at, (name, sample, leap)) in answers.into_iter().enumerate() {
        if agreeing.contains(&at) {
            samples.push(sample);
            report.leap = report.leap.or(leap);
        } else {
            report.falsetickers.push(name);
        }
    }
    intersect(&samples)
}

/// The range a sample allows, its low and high ends.
fn range(sample: &Sample) -> (i128, i128) {
    let offset = i128::from(sample.offset);
    let bound = i128::from(sample.bound);
    (offset - bound, offset + bound)
}

/// The ranges that share the point most of them share, by index, or `None`
/// unless more than half do. Of points shared by equally many, the
/// earliest wins, so the order of the ranges doesn't matter.
fn majority(ranges: &[(i128, i128)]) -> Option<Vec<usize>> {
    let covering = |point: i128| {
        (0..ranges.len())
            .filter(|&at| ranges[at].0 <= point && point <= ranges[at].1)
            .collect::<Vec<_>>()
    };
    let (point, count) = ranges
        .iter()
        .map(|&(low, _)| (low, covering(low).len()))
        .min_by_key(|&(point, count)| (std::cmp::Reverse(count), point))?;
    (count * 2 > ranges.len()).then(|| covering(point))
}

/// One server's answer: its sample, and any leap second it announces.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Answer {
    sample: Sample,
    leap: Option<Leap>,
    /// The moment the request went out, which the sample is measured
    /// against.
    at: Moment,
}

impl Answer {
    /// The sample, measured against moment `stamped` instead. True time
    /// follows the monotonic clock from the moment the sample was measured
    /// against, so a step of the system clock since moves the offset, not
    /// true time. The bound widens by the drift over the monotonic time
    /// between, and by both moments' uncertainty.
    fn aged(self, stamped: Moment) -> Sample {
        let elapsed = stamped.monotonic.saturating_sub(self.at.monotonic);
        let moved = i128::from(stamped.wall) - i128::from(self.at.wall);
        let offset = i128::from(self.sample.offset) + i128::from(elapsed) - moved;
        Sample {
            offset: wall::clamp_i64(offset),
            bound: self
                .sample
                .bound
                .saturating_add(wall::drift(Duration::from_nanos(elapsed)))
                .saturating_add(self.at.uncertainty)
                .saturating_add(stamped.uncertainty),
        }
    }
}

/// When a reply to the request sent at `sent` came, on the system clock as
/// it read when the request went out: the monotonic time since, so a step
/// of the system clock between the two can't skew the round trip.
fn received(sent: Moment, time: &impl TimeSource) -> u64 {
    let elapsed = time.monotonic().saturating_sub(sent.monotonic);
    sent.wall.saturating_add(elapsed)
}

/// A moment before any request is sent.
const UNSENT: Moment = Moment {
    wall: 0,
    monotonic: 0,
    uncertainty: 0,
};

/// A connected socket that [`ask`] sends a request on and reads replies
/// from.
trait Datagrams {
    fn send(&self, packet: &[u8]) -> io::Result<usize>;

    /// Reads one datagram into `reply`, waiting at most `wait`.
    fn recv_within(&self, reply: &mut [u8], wait: Duration) -> io::Result<usize>;
}

impl Datagrams for UdpSocket {
    fn send(&self, packet: &[u8]) -> io::Result<usize> {
        UdpSocket::send(self, packet)
    }

    fn recv_within(&self, reply: &mut [u8], wait: Duration) -> io::Result<usize> {
        self.set_read_timeout(Some(wait))?;
        self.recv(reply)
    }
}

/// A UDP socket connected to `server`.
fn connected(server: SocketAddr) -> io::Result<UdpSocket> {
    let local: SocketAddr = match server {
        SocketAddr::V4(_) => (Ipv4Addr::UNSPECIFIED, 0).into(),
        SocketAddr::V6(_) => (Ipv6Addr::UNSPECIFIED, 0).into(),
    };
    let socket = UdpSocket::bind(local)?;
    socket.connect(server)?;
    Ok(socket)
}

/// The time left from `now` until `deadline`, or a timeout once none is.
fn left(deadline: Instant, now: Instant) -> io::Result<Duration> {
    let left = deadline.saturating_duration_since(now);
    if left.is_zero() {
        return Err(io::Error::new(
            io::ErrorKind::TimedOut,
            "no reply came in time",
        ));
    }
    Ok(left)
}

/// Sends a request `packet` builds to each of `addresses` in turn, a fresh
/// one for each, on the socket `connect` gives, until one answers in a way
/// `accept` takes, all by `deadline` as `now` reads the time. Each address
/// gets an equal share of the time left, the last all of it, so a silent
/// address can't starve a working one; one that refuses gives way at once.
/// Packets `accept` passes over, such as a late reply to an earlier
/// request, are skipped. A request `packet` can't build ends the asking.
fn ask<S: Datagrams, R>(
    addresses: &[SocketAddr],
    deadline: Instant,
    now: impl Fn() -> Instant,
    mut connect: impl FnMut(SocketAddr) -> io::Result<S>,
    mut packet: impl FnMut() -> Result<Vec<u8>, ClockError>,
    mut accept: impl FnMut(&[u8]) -> Option<Result<R, ClockError>>,
) -> Result<R, ClockError> {
    let mut failed = ClockError::NoServers;
    'addresses: for (at, &address) in addresses.iter().enumerate() {
        let started = now();
        let until = started + share(left(deadline, started)?, addresses.len() - at);
        let socket = match connect(address) {
            Ok(socket) => socket,
            Err(error) => {
                failed = error.into();
                continue;
            }
        };
        if let Err(error) = socket.send(&packet()?) {
            failed = error.into();
            continue;
        }
        loop {
            let wait = match left(until, now()) {
                Ok(wait) => wait,
                Err(error) => {
                    failed = error.into();
                    continue 'addresses;
                }
            };
            let mut reply = [0; REPLY];
            match socket.recv_within(&mut reply, wait) {
                Ok(length) => {
                    if let Some(result) = accept(&reply[..length]) {
                        return result;
                    }
                }
                Err(error) => {
                    failed = error.into();
                    continue 'addresses;
                }
            }
        }
    }
    Err(failed)
}

/// An equal share of `left` for each of `addresses` still to try.
pub(crate) fn share(left: Duration, addresses: usize) -> Duration {
    left / u32::try_from(addresses.max(1)).unwrap_or(u32::MAX)
}

fn query(server: &str, lookups: &Lookups, time: &impl TimeSource) -> Result<Answer, ClockError> {
    let deadline = Instant::now() + TIMEOUT;
    let addresses = lookups.resolve_by(server, deadline)?;
    let sent = Cell::new(UNSENT);
    let packet = || {
        sent.set(time.moment());
        Ok(request(sent.get().wall).to_vec())
    };
    ask(
        &addresses,
        deadline,
        Instant::now,
        connected,
        packet,
        |reply| answer(reply, sent.get(), received(sent.get(), time)),
    )
}

/// Asks an NTS server, running a key exchange first when its association
/// has no cookie left, and gives the association back.
fn query_nts(
    host: &str,
    tls: &Arc<ClientConfig>,
    association: Option<Association>,
    servers: &Servers,
    time: &impl TimeSource,
) -> (Reply, Option<Association>) {
    let association = match association.filter(|association| !association.cookies.is_empty()) {
        Some(association) => association,
        None => match nts::exchange(host, &servers.lookups, tls) {
            Ok(association) => association,
            Err(failed) => return (Reply::unauthenticated(Err(failed)), None),
        },
    };
    let mut association = association;
    let reply = ask_nts(&mut association, &servers.lookups, time)
        .unwrap_or_else(|failed| Reply::unauthenticated(Err(failed)));
    (reply, Some(association))
}

/// One NTS exchange. Each address the server's name resolves to gets a
/// request of its own, with a fresh cookie, since NTS spends each once so
/// requests can't be linked. A NAK, the server saying it no longer knows
/// our cookies, empties the association, so the next sync exchanges keys
/// again.
fn ask_nts(
    association: &mut Association,
    lookups: &Lookups,
    time: &impl TimeSource,
) -> Result<Reply, ClockError> {
    let deadline = Instant::now() + TIMEOUT;
    let addresses = lookups.resolve_by(&association.server, deadline)?;
    let association = RefCell::new(association);
    let sent = Cell::new((UNSENT, [0; 32]));
    let packet = || {
        let moment = time.moment();
        let unique = nts::random()?;
        let packet = association
            .borrow_mut()
            .request(request(moment.wall), unique)?;
        sent.set((moment, unique));
        Ok(packet)
    };
    ask(
        &addresses,
        deadline,
        Instant::now,
        connected,
        packet,
        |reply| {
            let (sent, unique) = sent.get();
            if let Some(header) = association.borrow_mut().verify(reply, &unique) {
                return Some(Ok(Reply {
                    result: authenticated(header, sent, received(sent, time)),
                    authenticated: true,
                }));
            }
            if nak(reply, sent.wall, &unique) {
                association.borrow_mut().cookies.clear();
                return Some(Err(NtsError::Nak.into()));
            }
            None
        },
    )
}

/// Whether `reply` is an NTS NAK to the request sent at `sent` with
/// `unique`: a Kiss-o'-Death `NTSN`, which comes unauthenticated but echoes
/// the request's time and identifier.
fn nak(reply: &[u8], sent: u64, unique: &[u8; 32]) -> bool {
    let Some((header, extensions)) = reply.split_at_checked(PACKET) else {
        return false;
    };
    let echoed = nts::fields(extensions).is_some_and(|fields| {
        fields
            .iter()
            .any(|&(_, kind, body)| kind == nts::UNIQUE_ID && body == unique)
    });
    echoed && reply_to(header, sent).is_some() && header[1] == 0 && &header[12..16] == b"NTSN"
}

/// `reply`, when it is a server's reply to the request sent at `sent`: 48
/// bytes, in server mode, echoing its transmit time as the origin.
fn reply_to(reply: &[u8], sent: u64) -> Option<&[u8; PACKET]> {
    let reply: &[u8; PACKET] = reply.try_into().ok()?;
    (reply[0] & 0b111 == 4 && reply[24..32] == to_ntp(sent).to_be_bytes()).then_some(reply)
}

/// A client request, version 4, with `sent` as its transmit time, which the
/// server echoes back as the origin.
fn request(sent: u64) -> [u8; PACKET] {
    let mut packet = [0; PACKET];
    packet[0] = 0x23;
    packet[40..48].copy_from_slice(&to_ntp(sent).to_be_bytes());
    packet
}

/// What a server's reply to the request sent at moment `sent` gives, with
/// `received` when it came on the system clock as `sent` read it. `None`
/// when it isn't a server's reply to that request, as a stray or forged
/// datagram, which the query then passes over. A reply with stratum 0 is
/// a Kiss-o'-Death, whose code is in the reference id.
fn answer(reply: &[u8], sent: Moment, received: u64) -> Option<Result<Answer, ClockError>> {
    Some(measure(reply_to(reply, sent.wall)?, sent, received))
}

/// [`answer`], for a reply NTS authenticated. Only the server could have
/// sent it, so one that doesn't answer the request is refused rather than
/// passed over.
fn authenticated(reply: &[u8], sent: Moment, received: u64) -> Result<Answer, ClockError> {
    answer(reply, sent, received).unwrap_or(Err(ClockError::Reply("it doesn't answer the request")))
}

/// [`answer`], for a reply known to answer the request.
fn measure(reply: &[u8; PACKET], sent: Moment, received: u64) -> Result<Answer, ClockError> {
    let word =
        |at: usize| u32::from_be_bytes([reply[at], reply[at + 1], reply[at + 2], reply[at + 3]]);
    let stamp = |at: usize| (u64::from(word(at)) << 32) + u64::from(word(at + 4));
    let (sent, at) = (sent.wall, sent);
    if reply[1] == 0 {
        return Err(ClockError::Kiss(word(12).to_be_bytes()));
    }
    let leap = match reply[0] >> 6 {
        0 => None,
        1 => Some(Leap::Insert),
        2 => Some(Leap::Delete),
        _ => return Err(ClockError::Reply("the server isn't synchronized")),
    };
    if reply[1] > 15 {
        return Err(ClockError::Reply("the server isn't synchronized"));
    }
    let (t1, t4) = (i128::from(sent), i128::from(received));
    let t2 = from_ntp(stamp(32), sent);
    let t3 = from_ntp(stamp(40), sent);
    let offset = ((t2 - t1) + (t3 - t4)) / 2;
    let round_trip = ((t4 - t1) - (t3 - t2)).max(0);
    let bound = round_trip / 2 + short(word(4)) / 2 + short(word(8));
    let sample = Sample {
        offset: i64::try_from(offset).map_err(|_| ClockError::Reply("offset out of range"))?,
        bound: u64::try_from(bound).unwrap_or(u64::MAX),
    };
    Ok(Answer { sample, leap, at })
}

/// Runs the reply parser on arbitrary bytes, for the fuzzer. The first 16
/// bytes are the send and receive times. When the first of them is odd,
/// the reply's origin is set to match the send time, so the arithmetic
/// past that check is reached too.
#[cfg(fuzzing)]
pub fn fuzz_answer(data: &[u8]) {
    let Some((sent, rest)) = data.split_first_chunk::<8>() else {
        return;
    };
    let Some((received, reply)) = rest.split_first_chunk::<8>() else {
        return;
    };
    let mut sent_at = UNSENT;
    sent_at.wall = u64::from_le_bytes(*sent);
    let received = u64::from_le_bytes(*received);
    let mut reply = reply.to_vec();
    if sent_at.wall % 2 == 1 && reply.len() >= 32 {
        reply[24..32].copy_from_slice(&to_ntp(sent_at.wall).to_be_bytes());
    }
    let _ = answer(&reply, sent_at, received);
}

/// NTP's short format, 16.16 fixed-point seconds, in nanoseconds.
fn short(value: u32) -> i128 {
    (i128::from(value) * NANOS) >> 16
}

/// Unix nanoseconds as an NTP timestamp: 32.32 fixed-point seconds since
/// 1900, wrapping every 2^32 seconds.
fn to_ntp(nanos: u64) -> u64 {
    let nanos = i128::from(nanos);
    let seconds = (nanos / NANOS + UNIX_EPOCH_SECONDS) as u32;
    let fraction = ((nanos % NANOS) << 32) / NANOS;
    (u64::from(seconds) << 32) + fraction as u64
}

/// An NTP timestamp as Unix nanoseconds, in whichever 2^32-second era puts
/// it nearest `near`.
fn from_ntp(stamp: u64, near: u64) -> i128 {
    let seconds = i128::from(stamp >> 32);
    let near = i128::from(near) / NANOS + UNIX_EPOCH_SECONDS;
    let era = (near - seconds + (1 << 31)).div_euclid(1 << 32);
    let seconds = seconds + (era << 32) - UNIX_EPOCH_SECONDS;
    seconds * NANOS + ((i128::from(stamp & 0xffff_ffff) * NANOS) >> 32)
}

/// The range every sample allows, or [`ClockError::Disagree`] when two
/// don't overlap.
fn intersect(samples: &[Sample]) -> Result<Sample, ClockError> {
    if samples.is_empty() {
        return Err(ClockError::NoServers);
    }
    let (low, high) = wall::meet(samples.iter().map(range)).ok_or(ClockError::Disagree)?;
    let middle = (low + high).div_euclid(2);
    Ok(Sample {
        // Both ends came from i64 offsets, so their middle is one too.
        offset: middle as i64,
        bound: u64::try_from(high - middle).unwrap_or(u64::MAX),
    })
}

#[cfg(test)]
mod tests {
    use std::cell::RefCell;

    use proptest::{collection::vec, prelude::*};

    use super::*;

    /// 2026-10-08T00:00:00Z.
    const NOW: u64 = 1_791_417_600_000_000_000;

    /// 2100-01-01T00:00:00Z, in NTP's second era.
    const LATER: u64 = 4_102_444_800_000_000_000;

    fn samples() -> impl Strategy<Value = Vec<Sample>> {
        let sample = (
            -1_000_000_000_000i64..1_000_000_000_000,
            0u64..10_000_000_000,
        )
            .prop_map(|(offset, bound)| Sample { offset, bound });
        vec(sample, 1..6)
    }

    proptest! {
        #[test]
        fn the_majority_shares_a_point_and_doesnt_depend_on_order(
            ranges in vec((-1_000i128..1_000, 0i128..500), 1..8),
        ) {
            let ranges: Vec<_> = ranges.into_iter().map(|(at, bound)| (at - bound, at + bound)).collect();
            let mut reversed = ranges.clone();
            reversed.reverse();
            let kept = |ranges: &[(i128, i128)], indices: Option<Vec<usize>>| {
                indices.map(|indices| {
                    let mut kept: Vec<_> = indices.into_iter().map(|at| ranges[at]).collect();
                    kept.sort_unstable();
                    kept
                })
            };
            let forward = kept(&ranges, majority(&ranges));
            prop_assert_eq!(&forward, &kept(&reversed, majority(&reversed)));
            // The most ranges any point is in.
            let most = ranges
                .iter()
                .map(|&(low, _)| ranges.iter().filter(|r| r.0 <= low && low <= r.1).count())
                .max()
                .unwrap();
            match forward {
                Some(kept) => {
                    prop_assert_eq!(kept.len(), most);
                    prop_assert!(most * 2 > ranges.len());
                    let low = kept.iter().map(|r| r.0).max().unwrap();
                    let high = kept.iter().map(|r| r.1).min().unwrap();
                    prop_assert!(low <= high);
                }
                None => prop_assert!(most * 2 <= ranges.len()),
            }
        }

        #[test]
        fn a_timestamp_round_trips_in_either_era(nanos in 0..LATER) {
            let back = from_ntp(to_ntp(nanos), nanos);
            prop_assert!((back - i128::from(nanos)).abs() <= 1);
        }

        #[test]
        fn a_timestamp_reads_back_from_up_to_68_years_away(
            nanos in NOW..LATER,
            away in -2_000_000_000i64..2_000_000_000,
        ) {
            let near = nanos.saturating_add_signed(away * 1_000_000_000);
            let back = from_ntp(to_ntp(nanos), near);
            prop_assert!((back - i128::from(nanos)).abs() <= 1);
        }

        #[test]
        fn the_intersection_is_inside_every_range(samples in samples()) {
            let low = samples.iter().map(|s| range(s).0).max().unwrap();
            let high = samples.iter().map(|s| range(s).1).min().unwrap();
            match intersect(&samples) {
                Ok(met) => {
                    prop_assert!(low <= high);
                    for sample in &samples {
                        let (l, h) = range(sample);
                        prop_assert!((l..=h).contains(&i128::from(met.offset)));
                    }
                    // The met range covers the intersection, rounding up by
                    // at most a nanosecond.
                    let (l, h) = range(&met);
                    prop_assert!(l <= low && high <= h && (h - l) - (high - low) <= 1);
                }
                Err(ClockError::Disagree) => prop_assert!(low > high),
                Err(other) => prop_assert!(false, "{other:?}"),
            }
        }

        #[test]
        fn the_intersection_doesnt_depend_on_order(samples in samples()) {
            let mut reversed = samples.clone();
            reversed.reverse();
            prop_assert_eq!(intersect(&samples).ok(), intersect(&reversed).ok());
        }

        #[test]
        fn any_reply_is_parsed_or_refused_without_panicking(
            bytes in vec(any::<u8>(), 0..64),
            sent: u64,
            received: u64,
            origin_matches: bool,
        ) {
            let mut bytes = bytes;
            if origin_matches && bytes.len() >= 32 {
                bytes[24..32].copy_from_slice(&to_ntp(sent).to_be_bytes());
            }
            let _ = measured(&bytes, sent, received);
        }
    }

    fn reply(origin: u64, receive: u64, transmit: u64) -> [u8; PACKET] {
        let mut packet = [0; PACKET];
        packet[0] = 0x24;
        packet[1] = 2;
        packet[4..8].copy_from_slice(&0x0000_8000u32.to_be_bytes());
        packet[8..12].copy_from_slice(&0x0001_0000u32.to_be_bytes());
        packet[24..32].copy_from_slice(&to_ntp(origin).to_be_bytes());
        packet[32..40].copy_from_slice(&to_ntp(receive).to_be_bytes());
        packet[40..48].copy_from_slice(&to_ntp(transmit).to_be_bytes());
        packet
    }

    #[test]
    fn a_timestamp_round_trips_to_the_nanosecond() {
        for nanos in [NOW, NOW + 999_999_999, 0, 1] {
            let back = from_ntp(to_ntp(nanos), nanos);
            assert!((back - i128::from(nanos)).abs() <= 1, "{nanos}");
        }
    }

    #[test]
    fn a_timestamp_in_the_next_era_reads_after_2036() {
        // 2036-02-07T06:28:16Z, when NTP's seconds wrap to zero.
        let wrap = (1u64 << 32) - 2_208_988_800;
        let after = (wrap + 10) * 1_000_000_000;
        assert_eq!(to_ntp(after) >> 32, 10);
        assert_eq!(from_ntp(to_ntp(after), after), i128::from(after));
        let before = (wrap - 10) * 1_000_000_000;
        assert_eq!(from_ntp(to_ntp(before), after), i128::from(before));
        // 2100-01-01T00:00:00Z, deep in the second era.
        let later = 4_102_444_800 * 1_000_000_000;
        assert_eq!(from_ntp(to_ntp(later), later), i128::from(later));
    }

    #[test]
    fn a_unix_time_is_seconds_since_1900() {
        assert_eq!(to_ntp(0), 2_208_988_800 << 32);
        assert_eq!(to_ntp(500_000_000), (2_208_988_800 << 32) | (1 << 31));
        assert_eq!(from_ntp((2_208_988_800 << 32) | (1 << 31), 0), NANOS / 2);
    }

    #[test]
    fn a_short_is_sixteen_bits_of_seconds() {
        assert_eq!(short(0x0001_0000), NANOS);
        assert_eq!(short(0x0000_8000), NANOS / 2);
    }

    #[test]
    fn a_request_is_a_version_4_client_packet_carrying_its_send_time() {
        let packet = request(NOW);
        assert_eq!(packet[0], 0x23);
        assert_eq!(packet[1..40], [0; 39]);
        assert_eq!(packet[40..48], to_ntp(NOW).to_be_bytes());
    }

    #[test]
    fn a_reply_gives_the_offset_and_the_root_distance() {
        // The server is 5 s ahead; the request takes 10 ms out and 30 ms
        // back, and the server holds it 2 ms.
        let ms = 1_000_000;
        let server = 5_000 * ms;
        let packet = reply(NOW, NOW + server + 10 * ms, NOW + server + 12 * ms);
        let sample = measured(&packet, NOW, NOW + 42 * ms)
            .unwrap()
            .unwrap()
            .sample;
        // ((10 + 5000) + (5012 - 42)) / 2 = 4990 ms, the round trip is
        // 42 - 2 = 40 ms, and the root delay and dispersion are 0.5 s and 1 s.
        assert!((sample.offset - 4_990 * ms as i64).abs() <= 1);
        assert!(sample.bound.abs_diff(20 * ms + 250 * ms + 1_000 * ms) <= 1);
    }

    #[test]
    fn a_reply_whose_clock_ran_backwards_has_no_negative_round_trip() {
        let packet = reply(NOW, NOW + 50, NOW + 100);
        let sample = measured(&packet, NOW, NOW + 10).unwrap().unwrap().sample;
        assert_eq!(sample.bound, 250_000_000 + 1_000_000_000);
    }

    #[test]
    fn stratum_0_is_a_kiss_o_death_with_its_code() {
        let mut kiss = reply(NOW, NOW, NOW);
        kiss[0] = 0xe4;
        kiss[1] = 0;
        kiss[12..16].copy_from_slice(b"RATE");
        assert!(
            matches!(measured(&kiss, NOW, NOW), Some(Err(ClockError::Kiss(code))) if &code == b"RATE")
        );
        assert_eq!(
            ClockError::Kiss(*b"DENY").to_string(),
            "the NTP server sent Kiss-o'-Death DENY"
        );
    }

    #[test]
    fn a_reply_carries_the_leap_second_it_announces() {
        let leap = |indicator: u8| {
            let mut packet = reply(NOW, NOW, NOW);
            packet[0] = indicator << 6 | 0x24;
            measured(&packet, NOW, NOW).unwrap().unwrap().leap
        };
        assert_eq!(leap(0), None);
        assert_eq!(leap(1), Some(Leap::Insert));
        assert_eq!(leap(2), Some(Leap::Delete));
    }

    #[test]
    fn the_majority_is_more_than_half() {
        assert_eq!(majority(&[(0, 10), (5, 15), (20, 30)]), Some(vec![0, 1]));
        assert_eq!(majority(&[(0, 10), (20, 30)]), None);
        assert_eq!(majority(&[(0, 10), (10, 20), (30, 40), (31, 41)]), None);
        assert_eq!(
            majority(&[(0, 10), (10, 20), (10, 15), (30, 40)]),
            Some(vec![0, 1, 2])
        );
        assert_eq!(majority(&[(3, 3)]), Some(vec![0]));
        assert_eq!(majority(&[]), None);
        // Two points shared by three of four: the earlier wins.
        let ranges = [(0, 10), (5, 20), (5, 20), (15, 30)];
        assert_eq!(majority(&ranges), Some(vec![0, 1, 2]));
    }

    #[test]
    fn each_address_gets_an_equal_share_of_the_time_left() {
        let second = Duration::from_secs(1);
        assert_eq!(share(second, 4), Duration::from_millis(250));
        assert_eq!(share(second, 1), second);
        assert_eq!(share(second, 0), second);
    }

    /// How a simulated address treats a request, by its port.
    const SILENT: u16 = 1;
    const REFUSES: u16 = 2;
    const ANSWERS: u16 = 3;
    const UNREACHABLE: u16 = 4;
    const UNSENDABLE: u16 = 5;

    /// Addresses [`ask`] reaches by their port, on a clock that moves only
    /// while an address keeps it waiting. It notes each wait it is given.
    struct Simulation {
        start: Instant,
        passed: Cell<Duration>,
        waits: RefCell<Vec<(u16, Duration)>>,
    }

    impl Simulation {
        fn new() -> Self {
            Self {
                start: Instant::now(),
                passed: Cell::new(Duration::ZERO),
                waits: RefCell::default(),
            }
        }

        fn now(&self) -> Instant {
            self.start + self.passed.get()
        }

        fn pass(&self, by: Duration) {
            self.passed.set(self.passed.get() + by);
        }

        fn waits(&self) -> Vec<(u16, Duration)> {
            self.waits.borrow().clone()
        }

        /// Asks the addresses at `ports`, by a deadline a second from the
        /// start, for a reply `accept` takes.
        fn ask(
            &self,
            ports: &[u16],
            accept: impl FnMut(&[u8]) -> Option<Result<u8, ClockError>>,
        ) -> Result<u8, ClockError> {
            self.ask_with(ports, || Ok(Vec::new()), accept)
        }

        /// [`Simulation::ask`], with requests `packet` builds.
        fn ask_with(
            &self,
            ports: &[u16],
            packet: impl FnMut() -> Result<Vec<u8>, ClockError>,
            accept: impl FnMut(&[u8]) -> Option<Result<u8, ClockError>>,
        ) -> Result<u8, ClockError> {
            let addresses: Vec<_> = ports
                .iter()
                .map(|&port| SocketAddr::from(([192, 0, 2, 1], port)))
                .collect();
            let connect = |address: SocketAddr| {
                if address.port() == UNREACHABLE {
                    return Err(io::ErrorKind::NetworkUnreachable.into());
                }
                Ok(Simulated {
                    simulation: self,
                    port: address.port(),
                    replies: Cell::new(0),
                })
            };
            let deadline = self.start + Duration::from_secs(1);
            ask(&addresses, deadline, || self.now(), connect, packet, accept)
        }
    }

    /// A socket to a simulated address.
    struct Simulated<'s> {
        simulation: &'s Simulation,
        port: u16,
        replies: Cell<u8>,
    }

    impl Datagrams for Simulated<'_> {
        fn send(&self, packet: &[u8]) -> io::Result<usize> {
            if self.port == UNSENDABLE {
                return Err(io::ErrorKind::BrokenPipe.into());
            }
            Ok(packet.len())
        }

        fn recv_within(&self, reply: &mut [u8], wait: Duration) -> io::Result<usize> {
            self.simulation.waits.borrow_mut().push((self.port, wait));
            match self.port {
                ANSWERS => {
                    // Each reply takes 100 ms to come, and carries its number.
                    self.simulation.pass(Duration::from_millis(100));
                    reply[0] = self.replies.get();
                    self.replies.set(reply[0] + 1);
                    Ok(1)
                }
                REFUSES => Err(io::ErrorKind::ConnectionRefused.into()),
                _ => {
                    self.simulation.pass(wait);
                    Err(io::ErrorKind::TimedOut.into())
                }
            }
        }
    }

    fn first(reply: &[u8]) -> Option<Result<u8, ClockError>> {
        Some(Ok(reply[0]))
    }

    fn timed_out(asked: Result<u8, ClockError>) -> bool {
        matches!(asked, Err(ClockError::Io(failed)) if failed.kind() == io::ErrorKind::TimedOut)
    }

    fn ms(millis: u64) -> Duration {
        Duration::from_millis(millis)
    }

    #[test]
    fn a_silent_address_gives_the_next_its_share_of_the_time() {
        let simulation = Simulation::new();
        assert_eq!(simulation.ask(&[SILENT, ANSWERS], first).unwrap(), 0);
        assert_eq!(simulation.waits(), [(SILENT, ms(500)), (ANSWERS, ms(500))]);
    }

    #[test]
    fn the_last_address_waits_out_the_time_left() {
        let simulation = Simulation::new();
        assert!(timed_out(simulation.ask(&[SILENT, SILENT, SILENT], first)));
        let third = Duration::from_nanos(333_333_333);
        let rest = Duration::from_nanos(333_333_334);
        assert_eq!(
            simulation.waits(),
            [(SILENT, third), (SILENT, third), (SILENT, rest)]
        );
    }

    #[test]
    fn an_address_that_refuses_gives_way_at_once() {
        let simulation = Simulation::new();
        assert_eq!(simulation.ask(&[REFUSES, ANSWERS], first).unwrap(), 0);
        // The refusal took none of the time, so the next has all of it.
        assert_eq!(
            simulation.waits(),
            [(REFUSES, ms(500)), (ANSWERS, ms(1_000))]
        );
    }

    #[test]
    fn an_address_that_cant_be_reached_or_sent_to_gives_way() {
        let simulation = Simulation::new();
        let ports = [UNREACHABLE, UNSENDABLE, ANSWERS];
        assert_eq!(simulation.ask(&ports, first).unwrap(), 0);
        assert_eq!(simulation.waits(), [(ANSWERS, ms(1_000))]);
        let failed = Simulation::new().ask(&[UNSENDABLE], first);
        assert!(
            matches!(failed, Err(ClockError::Io(failed)) if failed.kind() == io::ErrorKind::BrokenPipe)
        );
    }

    #[test]
    fn a_reply_passed_over_leaves_the_time_left_for_the_next() {
        let simulation = Simulation::new();
        let after_the_first = |reply: &[u8]| (reply[0] > 0).then_some(Ok(reply[0]));
        assert_eq!(simulation.ask(&[ANSWERS], after_the_first).unwrap(), 1);
        assert_eq!(
            simulation.waits(),
            [(ANSWERS, ms(1_000)), (ANSWERS, ms(900))]
        );
    }

    #[test]
    fn replies_passed_over_are_read_until_the_time_is_up() {
        let simulation = Simulation::new();
        assert!(timed_out(simulation.ask(&[ANSWERS], |_| None)));
        let waits: Vec<_> = (1..=10)
            .rev()
            .map(|tenths| (ANSWERS, ms(tenths * 100)))
            .collect();
        assert_eq!(simulation.waits(), waits);
    }

    #[test]
    fn a_passed_deadline_asks_no_address() {
        let simulation = Simulation::new();
        simulation.pass(Duration::from_secs(1));
        assert!(timed_out(simulation.ask(&[ANSWERS], first)));
        assert!(simulation.waits().is_empty());
        let none = Simulation::new().ask(&[], first);
        assert!(matches!(none, Err(ClockError::NoServers)));
    }

    fn moment(wall: u64, monotonic: u64, uncertainty: u64) -> Moment {
        Moment {
            wall,
            monotonic,
            uncertainty,
        }
    }

    /// [`answer`] to a request sent when the system clock read `sent`.
    fn measured(packet: &[u8], sent: u64, received: u64) -> Option<Result<Answer, ClockError>> {
        answer(packet, moment(sent, 0, 0), received)
    }

    #[test]
    fn an_answer_ages_by_the_drift_since_it_was_measured() {
        let answer = Answer {
            sample: Sample {
                offset: -3,
                bound: 7,
            },
            leap: None,
            at: moment(50_000_000_000, 1_000_000_000, 2),
        };
        // Two seconds at 500 ppm: 1 ms, and both moments' uncertainty.
        assert_eq!(
            answer.aged(moment(52_000_000_000, 3_000_000_000, 3)),
            Sample {
                offset: -3,
                bound: 7 + 1_000_000 + 2 + 3,
            }
        );
        assert_eq!(
            answer.aged(moment(50_000_000_000, 1_000_000_000, 0)).bound,
            9
        );
        assert_eq!(answer.aged(moment(49_000_000_000, 0, 0)).bound, 9);
    }

    #[test]
    fn an_answer_moves_true_time_with_the_monotonic_clock_across_a_step() {
        let answer = Answer {
            sample: Sample {
                offset: 10,
                bound: 7,
            },
            leap: None,
            at: moment(50_000_000_000, 1_000_000_000, 0),
        };
        // A second passes, and the system clock is stepped 50 ms ahead:
        // true time, read off the monotonic clock, is 50 ms behind it.
        let aged = answer.aged(moment(51_050_000_000, 2_000_000_000, 0));
        assert_eq!(aged.offset, 10 - 50_000_000);
        // And 50 ms back: 50 ms ahead of it.
        let aged = answer.aged(moment(50_950_000_000, 2_000_000_000, 0));
        assert_eq!(aged.offset, 10 + 50_000_000);
        // An offset past an i64 saturates.
        let far = Answer {
            sample: Sample {
                offset: i64::MAX,
                bound: 0,
            },
            ..answer
        };
        assert_eq!(far.aged(moment(0, 2_000_000_000, 0)).offset, i64::MAX);
        let far = Answer {
            sample: Sample {
                offset: i64::MIN,
                bound: 0,
            },
            ..answer
        };
        assert_eq!(
            far.aged(moment(u64::MAX, 1_000_000_000, 0)).offset,
            i64::MIN
        );
    }

    #[test]
    fn servers_vote_on_their_answers_moved_to_one_moment() {
        let ms = 1_000_000;
        let wall = 50_000_000_000;
        let reply = |offset: i64, sent: Moment| Reply {
            result: Ok(Answer {
                sample: Sample {
                    offset,
                    bound: 10 * ms,
                },
                leap: None,
                at: sent,
            }),
            authenticated: false,
        };
        // Two requests go out, the system clock steps 50 ms ahead, and the
        // third goes out: its offset is 50 ms less, for the same true time.
        let replies = vec![
            reply(0, moment(wall, 0, 0)),
            reply(0, moment(wall, 0, 0)),
            reply(-50 * ms as i64, moment(wall + 50 * ms, 0, 0)),
        ];
        let servers = Servers::new(["a", "b", "c"]);
        let mut peers: Vec<Peer> = (0..3).map(|_| Peer::default()).collect();
        let mut report = SyncReport::default();
        let stamped = moment(wall + 50 * ms, 0, 0);
        let sample = agree(
            &servers,
            &mut peers,
            &[0, 1, 2],
            replies,
            0,
            stamped,
            &mut report,
        );
        assert!(report.falsetickers.is_empty(), "{report:?}");
        assert_eq!(sample.unwrap().offset, -50 * ms as i64);
    }

    #[test]
    fn a_reply_comes_on_the_system_clock_as_it_read_at_the_request() {
        let time = crate::ManualTime::new(50_000_000_000);
        let sent = time.moment();
        time.advance(Duration::from_millis(30));
        time.step(-1_000_000_000);
        assert_eq!(received(sent, &time), 50_030_000_000);
    }

    #[test]
    fn a_request_that_cant_be_built_ends_the_asking() {
        let simulation = Simulation::new();
        let failed = simulation.ask_with(
            &[ANSWERS, ANSWERS],
            || Err(NtsError::NoCookieLeft.into()),
            |_| Some(Ok(0)),
        );
        assert!(matches!(
            failed,
            Err(ClockError::Nts(NtsError::NoCookieLeft))
        ));
    }

    /// Unix seconds as nanoseconds.
    fn unix(seconds: u64) -> u64 {
        seconds * 1_000_000_000
    }

    #[test]
    fn a_leap_second_falls_at_the_end_of_the_month() {
        // 2026-12-15T12:00Z, and the end of 2026.
        assert_eq!(end_of_month(unix(1_797_336_000)), unix(1_798_761_600));
        // A second before the end of June 2026, and a second into July.
        assert_eq!(end_of_month(unix(1_782_863_999)), unix(1_782_864_000));
        assert_eq!(end_of_month(unix(1_782_864_000)), unix(1_785_542_400));
        // February in a leap year, and in a common one.
        assert_eq!(end_of_month(unix(1_835_395_200)), unix(1_835_481_600));
        assert_eq!(end_of_month(unix(1_772_240_400)), unix(1_772_323_200));
        assert_eq!(end_of_month(0), unix(2_678_400));
        // 2100 isn't a leap year; 2000 was.
        assert_eq!(end_of_month(unix(4_107_478_800)), unix(4_107_542_400));
        assert_eq!(end_of_month(unix(951_804_000)), unix(951_868_800));
        // The last second of 2099.
        assert_eq!(end_of_month(unix(4_102_444_799)), unix(4_102_444_800));
        // January, which the March-based year counts last but one.
        assert_eq!(end_of_month(unix(1_799_971_200)), unix(1_801_440_000));
        // Past 2100-03-01, where the century's missing leap day counts.
        assert_eq!(end_of_month(unix(4_108_752_000)), unix(4_110_220_800));
        assert_eq!(end_of_month(unix(4_133_937_600)), unix(4_133_980_800));
        // 2100-03-01, the first day after the century's missing leap day.
        assert_eq!(end_of_month(unix(4_107_585_600)), unix(4_110_220_800));
        // 2400-02-29, the last day of a 400-year era.
        assert_eq!(end_of_month(unix(13_574_606_400)), unix(13_574_649_600));
    }

    #[test]
    fn a_leap_second_is_noted_for_the_end_of_the_month_true_time_is_in() {
        // The system clock reads a second before 2027; true time is a
        // second into it.
        let taken = Taken {
            sample: Sample {
                offset: 2_000_000_000,
                bound: 0,
            },
            at: moment(unix(1_798_761_599), 0, 0),
        };
        assert_eq!(leap_at(None, taken), None);
        assert_eq!(
            leap_at(Some(Leap::Insert), taken),
            Some(Nanos(unix(1_801_440_000)))
        );
    }

    #[test]
    fn a_rate_kiss_doubles_the_poll_and_holds_the_server() {
        let mut schedule = Schedule::default();
        assert!(schedule.askable(0));
        schedule.kissed(*b"RATE", 1_000, false);
        assert_eq!(schedule.poll, 2 * MIN_POLL);
        assert!(!schedule.askable(1_000 + 2 * MIN_POLL - 1));
        assert!(schedule.askable(1_000 + 2 * MIN_POLL));
        for _ in 0..20 {
            schedule.kissed(*b"RATE", 0, false);
        }
        // An unauthenticated RATE never holds a server longer than 1024 s.
        assert_eq!(schedule.poll, MAX_HOLD);
        assert!(schedule.askable(MAX_HOLD));
    }

    #[test]
    fn only_a_raised_poll_holds_a_server_after_it_is_asked() {
        let mut schedule = Schedule::default();
        schedule.asked(1_000);
        assert!(schedule.askable(1_000));
        schedule.kissed(*b"RATE", 0, false);
        schedule.asked(1_000);
        assert!(!schedule.askable(1_000 + 2 * MIN_POLL - 1));
        assert!(schedule.askable(1_000 + 2 * MIN_POLL));
    }

    #[test]
    fn an_unauthenticated_answer_halves_a_raised_poll() {
        let mut schedule = Schedule::default();
        for _ in 0..3 {
            schedule.kissed(*b"RATE", 0, false);
        }
        assert_eq!(schedule.poll, 8 * MIN_POLL);
        schedule.answered(false);
        assert_eq!(schedule.poll, 4 * MIN_POLL);
        schedule.answered(true);
        assert_eq!(schedule.poll, 4 * MIN_POLL);
        for _ in 0..3 {
            schedule.answered(false);
        }
        assert_eq!(schedule.poll, MIN_POLL);
        schedule.kissed(*b"DENY", 0, false);
        schedule.answered(true);
        assert!(!schedule.denied);
    }

    #[test]
    fn a_deny_or_rstr_kiss_stops_the_server_and_others_change_nothing() {
        for code in [*b"DENY", *b"RSTR"] {
            let mut schedule = Schedule::default();
            schedule.kissed(code, 1_000, false);
            assert!(schedule.denied);
            assert!(!schedule.askable(1_000 + MAX_HOLD - 1));
            assert!(schedule.askable(1_000 + MAX_HOLD));
        }
        let mut schedule = Schedule::default();
        schedule.kissed(*b"INIT", 5, false);
        assert!(schedule.askable(0));
        assert_eq!(schedule.poll, MIN_POLL);
    }

    #[test]
    fn a_nak_must_echo_the_requests_time_and_identifier() {
        let mut header = reply(NOW, NOW, NOW);
        header[0] = 0xe4;
        header[1] = 0;
        header[12..16].copy_from_slice(b"NTSN");
        let with = |unique: [u8; 32]| [header.to_vec(), nts::unique_id(&unique)].concat();
        assert!(nak(&with([4; 32]), NOW, &[4; 32]));
        assert!(!nak(&with([5; 32]), NOW, &[4; 32]));
        assert!(!nak(&header, NOW, &[4; 32]));
        assert!(!nak(&with([4; 32]), NOW + 1_000, &[4; 32]));
        assert!(!nak(&with([4; 32])[..47], NOW, &[4; 32]));
        let mut malformed = header.to_vec();
        malformed.extend([0, 1, 0, 3]);
        assert!(!nak(&malformed, NOW, &[4; 32]));
        for (at, byte) in [(0, 0xe3), (1, 2), (12, b'X')] {
            let mut other = with([4; 32]);
            other[at] = byte;
            assert!(!nak(&other, NOW, &[4; 32]), "{at}");
        }
    }

    #[test]
    fn a_bad_reply_is_refused() {
        let good = reply(NOW, NOW, NOW);
        let refused = |packet: &[u8], why: &str| match measured(packet, NOW, NOW) {
            Some(Err(ClockError::Reply(reason))) => assert_eq!(reason, why),
            other => panic!("{other:?}"),
        };
        let mut alarm = good;
        alarm[0] = 0xe4;
        refused(&alarm, "the server isn't synchronized");
        let mut unsynced = good;
        unsynced[1] = 16;
        refused(&unsynced, "the server isn't synchronized");
        let mut stratum_15 = good;
        stratum_15[1] = 15;
        assert!(measured(&stratum_15, NOW, NOW).unwrap().is_ok());
        // Answered at 1970 and received at the end of u64 time.
        match measured(&reply(NOW, 0, 0), NOW, u64::MAX) {
            Some(Err(ClockError::Reply(reason))) => assert_eq!(reason, "offset out of range"),
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn an_authenticated_reply_that_doesnt_answer_the_request_is_refused() {
        let refused = |packet: &[u8]| {
            matches!(
                authenticated(packet, moment(NOW, 0, 0), NOW),
                Err(ClockError::Reply("it doesn't answer the request"))
            )
        };
        assert!(refused(&reply(NOW + 1_000, NOW, NOW)));
        assert!(refused(&reply(NOW, NOW, NOW)[..47]));
        assert!(authenticated(&reply(NOW, NOW, NOW), moment(NOW, 0, 0), NOW).is_ok());
    }

    #[test]
    fn a_datagram_that_isnt_a_reply_to_the_request_is_passed_over() {
        let good = reply(NOW, NOW, NOW);
        assert!(measured(&good[..47], NOW, NOW).is_none());
        let mut client = good;
        client[0] = 0x23;
        assert!(measured(&client, NOW, NOW).is_none());
        assert!(measured(&reply(NOW + 1_000, NOW, NOW), NOW, NOW).is_none());
        let mut kiss = reply(NOW + 1_000, NOW, NOW);
        kiss[1] = 0;
        assert!(measured(&kiss, NOW, NOW).is_none());
    }

    #[test]
    fn samples_meet_in_their_intersection() {
        let sample = |offset, bound| Sample { offset, bound };
        assert_eq!(
            intersect(&[sample(100, 50), sample(130, 40)]).unwrap(),
            sample(120, 30)
        );
        assert_eq!(intersect(&[sample(-7, 2)]).unwrap(), sample(-7, 2));
        assert_eq!(
            intersect(&[sample(0, 5), sample(10, 5)]).unwrap(),
            sample(5, 0)
        );
        assert_eq!(
            intersect(&[sample(0, 1), sample(3, 1), sample(1, 1)]).ok(),
            None
        );
        assert!(matches!(intersect(&[]), Err(ClockError::NoServers)));
        assert!(matches!(
            intersect(&[sample(0, 4), sample(9, 4)]),
            Err(ClockError::Disagree)
        ));
    }

    #[test]
    fn an_odd_width_rounds_the_bound_up() {
        let sample = |offset, bound| Sample { offset, bound };
        // [-3, 0]: the middle is -2 and the bound 2, which covers -4..=0.
        assert_eq!(
            intersect(&[sample(-1, 2), sample(-2, 2)]).unwrap(),
            sample(-2, 2)
        );
    }
}
