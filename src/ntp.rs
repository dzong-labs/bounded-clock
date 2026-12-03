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
    servers::{Lookups, Server},
    status::Faults,
    wall::{self, LeapSecond, SECOND, Sample, Sampled, Taken},
};

const UNIX_EPOCH_SECONDS: i128 = 2_208_988_800;
const NANOS: i128 = SECOND as i128;
pub(crate) const PACKET: usize = 48;
const TIMEOUT: Duration = Duration::from_secs(1);

const MIN_ANSWERS: usize = 3;

const MIN_POLL: u64 = 64 * SECOND;

const MAX_HOLD: u64 = 1_024 * SECOND;

const MAX_POLL: u64 = (1 << 17) * SECOND;

const MAX_REPLY: usize = u16::MAX as usize;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Leap {
    Insert,
    Delete,
}

const DAY: u64 = 86_400 * SECOND;

// Howard Hinnant's civil_from_days and days_from_civil.
fn end_of_month(nanos: u64) -> u64 {
    let days = nanos / DAY + 719_468;
    let era = days / 146_097;
    let of_era = days % 146_097;
    let year_of_era = (of_era - of_era / 1_460 + of_era / 36_524 - of_era / 146_096) / 365;
    let of_year = of_era - (365 * year_of_era + year_of_era / 4 - year_of_era / 100);
    let month = (5 * of_year + 2) / 153;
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

#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct SyncReport {
    pub falsetickers: Vec<String>,
    pub unanswered: Vec<String>,
    pub kissed: Vec<(String, [u8; 4])>,
    pub denied: Vec<String>,
    pub overridden: Vec<String>,
    pub leaps: Vec<Leap>,
}

#[derive(Clone, Copy, Debug)]
struct Schedule {
    poll: u64,
    held_until: u64,
    denied: bool,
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
    fn asked(&mut self, now: u64) {
        if self.poll > MIN_POLL {
            self.held_until = now.saturating_add(self.poll);
        }
    }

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

    fn answered(&mut self, authenticated: bool) {
        self.denied = false;
        if !authenticated {
            self.poll = (self.poll / 2).max(MIN_POLL);
        }
    }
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
    pub fn sync(servers: Servers) -> Result<Self, ClockError> {
        Self::sync_with(servers, OsTime)
    }
}

impl<T: TimeSource> NtpClock<T> {
    pub fn sync_with(servers: Servers, time: T) -> Result<Self, ClockError> {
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
            ..ClockStatus::of(self.sampled.now(), self.faults.counts())
        }
    }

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

fn leap_at(announced: &[Leap], taken: Taken) -> Option<LeapSecond> {
    let earliest = taken.earliest();
    let end = end_of_month(earliest.0);
    let on_the_last_day = end - earliest.0 <= DAY;
    let leap = LeapSecond::of_kinds(end, announced)?;
    (on_the_last_day && !leap.passed_by(earliest)).then_some(leap)
}

#[derive(Debug, Default)]
struct Peer {
    schedule: Schedule,
    association: Option<Association>,
}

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
                        query_nts(&server.name, tls, association, &server.lookups, time)
                    } else {
                        let result = query(&server.name, &server.lookups, time);
                        (Reply::unauthenticated(result), None)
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
    let mut answers = Vec::new();
    let mut error = ClockError::NoServers;
    for (entry, reply) in asked.iter_mut().zip(replies) {
        let name = entry.server.name.clone();
        let schedule = &mut entry.peer.schedule;
        match reply.result {
            Ok(answer) => {
                schedule.answered(reply.authenticated);
                answers.push((name, answer.aged(stamped), answer.leap));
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
    if answers.len() < MIN_ANSWERS {
        return Err(ClockError::TooFewAnswers {
            answered: answers.len(),
        });
    }
    let ranges: Vec<_> = answers.iter().map(|(_, sample, _)| range(sample)).collect();
    let (low, high) = select(&ranges).ok_or(ClockError::Disagree)?;
    let mut announced = Vec::new();
    for ((name, _, leap), &range) in answers.into_iter().zip(&ranges) {
        if holds_a_majority_point(&ranges, range) {
            announced.extend(leap);
        } else {
            report.falsetickers.push(name);
        }
    }
    report.leaps = heeding_any(announced);
    Ok(sample_between(low, high))
}

fn heeding_any(mut announced: Vec<Leap>) -> Vec<Leap> {
    announced.sort();
    announced.dedup();
    announced
}

fn range(sample: &Sample) -> (i128, i128) {
    let offset = i128::from(sample.offset);
    let bound = i128::from(sample.bound);
    (offset - bound, offset + bound)
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Edge {
    Low,
    High,
}

fn majority_of(ranges: &[(i128, i128)]) -> usize {
    ranges.len() / 2 + 1
}

fn holds_a_majority_point(ranges: &[(i128, i128)], (from, to): (i128, i128)) -> bool {
    let majority = majority_of(ranges);
    let covering = |point: i128| {
        ranges
            .iter()
            .filter(|r| r.0 <= point && point <= r.1)
            .count()
    };
    ranges
        .iter()
        .map(|&(edge, _)| edge)
        .filter(|edge| (from..=to).contains(edge))
        .chain([from])
        .any(|point| covering(point) >= majority)
}

fn select(ranges: &[(i128, i128)]) -> Option<(i128, i128)> {
    let majority = majority_of(ranges);
    let mut edges: Vec<_> = ranges
        .iter()
        .flat_map(|&(low, high)| [(low, Edge::Low), (high, Edge::High)])
        .collect();
    edges.sort_unstable();
    let low = reached(edges.iter(), Edge::Low, majority)?;
    let high = reached(edges.iter().rev(), Edge::High, majority)?;
    Some((low, high))
}

fn reached<'e>(
    mut edges: impl Iterator<Item = &'e (i128, Edge)>,
    opening: Edge,
    majority: usize,
) -> Option<i128> {
    let mut covering = 0usize;
    edges
        .find(|&&(_, edge)| {
            if edge == opening {
                covering += 1;
            } else {
                covering -= 1;
            }
            covering >= majority
        })
        .map(|&(at, _)| at)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Answer {
    sample: Sample,
    leap: Option<Leap>,
    at: Moment,
}

impl Answer {
    fn aged(self, stamped: Moment) -> Sample {
        let elapsed = stamped.monotonic.saturating_sub(self.at.monotonic);
        let moved = i128::from(stamped.wall) - i128::from(self.at.wall);
        let offset = i128::from(self.sample.offset) + i128::from(elapsed) - moved;
        Sample {
            offset: wall::clamp_i64(offset),
            bound: self
                .sample
                .bound
                .saturating_add(wall::drift(Duration::from_nanos(elapsed))),
        }
    }
}

fn received(sent: Moment, time: &impl TimeSource) -> u64 {
    let elapsed = time.monotonic().saturating_sub(sent.monotonic);
    sent.wall.saturating_add(elapsed)
}

const UNSENT: Moment = Moment {
    wall: 0,
    monotonic: 0,
    uncertainty: 0,
};

trait Datagrams {
    fn send(&self, packet: &[u8]) -> io::Result<usize>;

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

fn connected(server: SocketAddr) -> io::Result<UdpSocket> {
    let local: SocketAddr = match server {
        SocketAddr::V4(_) => (Ipv4Addr::UNSPECIFIED, 0).into(),
        SocketAddr::V6(_) => (Ipv6Addr::UNSPECIFIED, 0).into(),
    };
    let socket = UdpSocket::bind(local)?;
    socket.connect(server)?;
    Ok(socket)
}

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

fn ask<S: Datagrams, R>(
    addresses: &[SocketAddr],
    deadline: Instant,
    now: impl Fn() -> Instant,
    mut connect: impl FnMut(SocketAddr) -> io::Result<S>,
    mut packet: impl FnMut() -> Result<Vec<u8>, ClockError>,
    mut accept: impl FnMut(&[u8]) -> Option<Result<R, ClockError>>,
) -> Result<R, ClockError> {
    let mut failed = ClockError::NoServers;
    let mut reply = vec![0; MAX_REPLY];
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
            match socket.recv_within(&mut reply, wait) {
                Ok(length) => {
                    if let Some(result) = reply.get(..length).and_then(&mut accept) {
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

pub(crate) fn share(left: Duration, addresses: usize) -> Duration {
    left / u32::try_from(addresses.max(1)).unwrap_or(u32::MAX)
}

fn query(server: &str, lookups: &Lookups, time: &impl TimeSource) -> Result<Answer, ClockError> {
    let deadline = Instant::now() + TIMEOUT;
    let addresses = lookups.resolve_by(server, deadline)?;
    let sent = Cell::new(UNSENT);
    let packet = || {
        sent.set(time.moment());
        Ok(Header::request(sent.get().wall).to_vec())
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

fn query_nts(
    host: &str,
    tls: &Arc<ClientConfig>,
    association: Option<Association>,
    lookups: &Lookups,
    time: &impl TimeSource,
) -> (Reply, Option<Association>) {
    let association = match association.filter(|association| !association.cookies.is_empty()) {
        Some(association) => association,
        None => match nts::exchange(host, lookups, tls) {
            Ok(association) => association,
            Err(failed) => return (Reply::unauthenticated(Err(failed)), None),
        },
    };
    let mut association = association;
    let reply = ask_nts(&mut association, lookups, time)
        .unwrap_or_else(|failed| Reply::unauthenticated(Err(failed)));
    (reply, Some(association))
}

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
        let nonce = nts::random()?;
        let packet =
            association
                .borrow_mut()
                .request(Header::request(moment.wall), unique, nonce)?;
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

fn nak(reply: &[u8], sent: u64, unique: &[u8; 32]) -> bool {
    let Some((header, extensions)) = reply.split_at_checked(PACKET) else {
        return false;
    };
    let echoed = nts::fields(extensions).is_some_and(|fields| {
        fields
            .iter()
            .any(|&(_, kind, body)| kind == nts::UNIQUE_ID && body == unique)
    });
    echoed
        && Header::replying(header, sent)
            .is_some_and(|header| header.is_kiss() && header.reference_id() == *b"NTSN")
}

struct Header<'a>(&'a [u8; PACKET]);

impl<'a> Header<'a> {
    const CLIENT_V4: u8 = 0x23;
    const SERVER_MODE: u8 = 4;
    const KISS_STRATUM: u8 = 0;
    const MAX_STRATUM: u8 = 15;
    const ROOT_DELAY: usize = 4;
    const ROOT_DISPERSION: usize = 8;
    const REFERENCE_ID: usize = 12;
    const ORIGIN: usize = 24;
    const RECEIVE: usize = 32;
    const TRANSMIT: usize = 40;

    fn request(sent: u64) -> [u8; PACKET] {
        let mut packet = [0; PACKET];
        packet[0] = Self::CLIENT_V4;
        packet[Self::TRANSMIT..].copy_from_slice(&to_ntp(sent).to_be_bytes());
        packet
    }

    fn replying(reply: &'a [u8], sent: u64) -> Option<Self> {
        let header = Self(reply.try_into().ok()?);
        (header.mode() == Self::SERVER_MODE && header.stamp::<{ Header::ORIGIN }>() == to_ntp(sent))
            .then_some(header)
    }

    fn leap_indicator(&self) -> u8 {
        self.0[0] >> 6
    }

    fn mode(&self) -> u8 {
        self.0[0] & 0b111
    }

    fn stratum(&self) -> u8 {
        self.0[1]
    }

    fn is_kiss(&self) -> bool {
        self.stratum() == Self::KISS_STRATUM
    }

    fn is_unsynchronized(&self) -> bool {
        self.stratum() > Self::MAX_STRATUM
    }

    fn root_delay(&self) -> u32 {
        self.word::<{ Header::ROOT_DELAY }>()
    }

    fn root_dispersion(&self) -> u32 {
        self.word::<{ Header::ROOT_DISPERSION }>()
    }

    fn reference_id(&self) -> [u8; 4] {
        self.word::<{ Header::REFERENCE_ID }>().to_be_bytes()
    }

    fn receive(&self) -> u64 {
        self.stamp::<{ Header::RECEIVE }>()
    }

    fn transmit(&self) -> u64 {
        self.stamp::<{ Header::TRANSMIT }>()
    }

    fn word<const AT: usize>(&self) -> u32 {
        const { assert!(AT + 4 <= PACKET) };
        self.0
            .get(AT..)
            .and_then(<[u8]>::first_chunk)
            .map_or(0, |word| u32::from_be_bytes(*word))
    }

    fn stamp<const AT: usize>(&self) -> u64 {
        const { assert!(AT + 8 <= PACKET) };
        self.0
            .get(AT..)
            .and_then(<[u8]>::first_chunk)
            .map_or(0, |stamp| u64::from_be_bytes(*stamp))
    }
}

fn answer(reply: &[u8], sent: Moment, received: u64) -> Option<Result<Answer, ClockError>> {
    Some(measure(
        &Header::replying(reply, sent.wall)?,
        sent,
        received,
    ))
}

fn authenticated(reply: &[u8], sent: Moment, received: u64) -> Result<Answer, ClockError> {
    answer(reply, sent, received).unwrap_or(Err(ClockError::Reply("it doesn't answer the request")))
}

fn measure(header: &Header, sent: Moment, received: u64) -> Result<Answer, ClockError> {
    if header.is_kiss() {
        return Err(ClockError::Kiss(header.reference_id()));
    }
    let leap = match header.leap_indicator() {
        0 => None,
        1 => Some(Leap::Insert),
        2 => Some(Leap::Delete),
        _ => return Err(ClockError::Reply("the server isn't synchronized")),
    };
    if header.is_unsynchronized() {
        return Err(ClockError::Reply("the server isn't synchronized"));
    }
    let (t1, t4) = (i128::from(sent.wall), i128::from(received));
    let t2 = from_ntp(header.receive(), sent.wall);
    let t3 = from_ntp(header.transmit(), sent.wall);
    let offset = ((t2 - t1) + (t3 - t4)) / 2;
    let round_trip = ((t4 - t1) - (t3 - t2)).max(0);
    let bound = round_trip / 2 + short(header.root_delay()) / 2 + short(header.root_dispersion());
    let sample = Sample {
        offset: i64::try_from(offset).map_err(|_| ClockError::Reply("offset out of range"))?,
        bound: u64::try_from(bound).unwrap_or(u64::MAX),
    };
    Ok(Answer {
        sample,
        leap,
        at: sent,
    })
}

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
    if sent_at.wall % 2 == 1
        && let Some(origin) = reply.get_mut(Header::ORIGIN..Header::ORIGIN + 8)
    {
        origin.copy_from_slice(&to_ntp(sent_at.wall).to_be_bytes());
    }
    let _ = answer(&reply, sent_at, received);
}

fn short(value: u32) -> i128 {
    (i128::from(value) * NANOS) >> 16
}

fn to_ntp(nanos: u64) -> u64 {
    let nanos = i128::from(nanos);
    let seconds = (nanos / NANOS + UNIX_EPOCH_SECONDS) as u32;
    let fraction = ((nanos % NANOS) << 32) / NANOS;
    (u64::from(seconds) << 32) + fraction as u64
}

fn from_ntp(stamp: u64, near: u64) -> i128 {
    let seconds = i128::from(stamp >> 32);
    let near = i128::from(near) / NANOS + UNIX_EPOCH_SECONDS;
    let era = (near - seconds + (1 << 31)).div_euclid(1 << 32);
    let seconds = seconds + (era << 32) - UNIX_EPOCH_SECONDS;
    seconds * NANOS + ((i128::from(stamp & 0xffff_ffff) * NANOS) >> 32)
}

fn sample_between(low: i128, high: i128) -> Sample {
    let offset = wall::clamp_i64((low + high).div_euclid(2));
    let middle = i128::from(offset);
    Sample {
        offset,
        bound: u64::try_from((high - middle).max(middle - low)).unwrap_or(u64::MAX),
    }
}

#[cfg(test)]
mod tests {
    use std::cell::RefCell;

    use proptest::{collection::vec, prelude::*};

    use super::*;

    type TestResult<T = ()> = Result<T, Box<dyn std::error::Error + Send + Sync>>;

    const NOW: u64 = 1_791_417_600_000_000_000;

    const LATER: u64 = 4_102_444_800_000_000_000;

    proptest! {
        #[test]
        fn the_selection_spans_every_point_a_majority_covers_and_no_other_edge(
            ranges in vec((-1_000i128..1_000, 0i128..500), 1..8),
        ) {
            let ranges: Vec<_> = ranges.into_iter().map(|(at, bound)| (at - bound, at + bound)).collect();
            let majority = ranges.len() / 2 + 1;
            let covering = |point: i128| ranges.iter().filter(|r| r.0 <= point && point <= r.1).count();
            let covered: Vec<i128> = ranges
                .iter()
                .flat_map(|&(low, high)| [low, high])
                .filter(|&edge| covering(edge) >= majority)
                .collect();
            let mut reversed = ranges.clone();
            reversed.reverse();
            prop_assert_eq!(select(&ranges), select(&reversed));
            match select(&ranges) {
                Some((low, high)) => {
                    prop_assert_eq!(covered.iter().min(), Some(&low));
                    prop_assert_eq!(covered.iter().max(), Some(&high));
                }
                None => prop_assert!(covered.is_empty()),
            }
        }

        #[test]
        fn the_selection_holds_a_time_most_servers_hold_whatever_the_rest_say(
            actual in -1_000i128..1_000,
            honest in vec((0i128..500, 0i128..500), 1..5),
            lying in vec((-2_000i128..2_000, 0i128..500), 0..4),
        ) {
            let lying = lying.into_iter().take(honest.len().saturating_sub(1));
            let ranges: Vec<_> = honest
                .iter()
                .map(|&(below, above)| (actual - below, actual + above))
                .chain(lying.map(|(at, bound)| (at - bound, at + bound)))
                .collect();
            let Some((low, high)) = select(&ranges) else {
                return Err(TestCaseError::fail("a majority holds the actual time"));
            };
            prop_assert!(low <= actual && actual <= high, "{ranges:?} gave {low}..={high}");
            for &honest in ranges.iter().take(honest.len()) {
                prop_assert!(holds_a_majority_point(&ranges, honest), "{honest:?} named a falseticker");
            }
        }

        #[test]
        fn a_falseticker_holds_no_point_a_majority_covers(
            ranges in vec((-50i128..50, 0i128..30), 1..8),
            asked in (-80i128..80, 0i128..30),
        ) {
            let ranges: Vec<_> = ranges.into_iter().map(|(at, bound)| (at - bound, at + bound)).collect();
            let (from, to) = (asked.0 - asked.1, asked.0 + asked.1);
            let majority = majority_of(&ranges);
            let any_point = (from..=to)
                .any(|point| ranges.iter().filter(|r| r.0 <= point && point <= r.1).count() >= majority);
            prop_assert_eq!(holds_a_majority_point(&ranges, (from, to)), any_point);
        }

        #[test]
        fn a_sample_between_two_points_covers_them_or_is_unbounded(
            low in any::<i128>().prop_map(|at| at >> 62),
            width in any::<u64>(),
        ) {
            let high = low + i128::from(width);
            let sample = sample_between(low, high);
            let (from, to) = range(&sample);
            prop_assert!(
                sample.bound == u64::MAX || (from <= low && high <= to),
                "{low}..={high} gave {from}..={to}"
            );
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
        fn any_reply_is_parsed_or_refused_without_panicking(
            bytes in vec(any::<u8>(), 0..64),
            sent: u64,
            received: u64,
            origin_matches: bool,
        ) {
            let mut bytes = bytes;
            if origin_matches && let Some(origin) = bytes.get_mut(24..32) {
                origin.copy_from_slice(&to_ntp(sent).to_be_bytes());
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
        let wrap = (1u64 << 32) - 2_208_988_800;
        let after = (wrap + 10) * 1_000_000_000;
        assert_eq!(to_ntp(after) >> 32, 10);
        assert_eq!(from_ntp(to_ntp(after), after), i128::from(after));
        let before = (wrap - 10) * 1_000_000_000;
        assert_eq!(from_ntp(to_ntp(before), after), i128::from(before));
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
        let packet = Header::request(NOW);
        assert_eq!(packet[0], 0x23);
        assert_eq!(packet[1..40], [0; 39]);
        assert_eq!(packet[40..48], to_ntp(NOW).to_be_bytes());
    }

    #[test]
    fn a_reply_gives_the_offset_and_the_root_distance() -> TestResult {
        let ms = 1_000_000;
        let server = 5_000 * ms;
        let packet = reply(NOW, NOW + server + 10 * ms, NOW + server + 12 * ms);
        let sample = measured(&packet, NOW, NOW + 42 * ms)
            .ok_or("not a reply")??
            .sample;
        assert!((sample.offset - 4_990 * ms as i64).abs() <= 1);
        assert!(sample.bound.abs_diff(20 * ms + 250 * ms + 1_000 * ms) <= 1);
        Ok(())
    }

    #[test]
    fn a_reply_whose_clock_ran_backwards_has_no_negative_round_trip() -> TestResult {
        let packet = reply(NOW, NOW + 50, NOW + 100);
        let sample = measured(&packet, NOW, NOW + 10)
            .ok_or("not a reply")??
            .sample;
        assert_eq!(sample.bound, 250_000_000 + 1_000_000_000);
        Ok(())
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
    fn a_reply_carries_the_leap_second_it_announces() -> TestResult {
        let leap = |indicator: u8| -> TestResult<Option<Leap>> {
            let mut packet = reply(NOW, NOW, NOW);
            packet[0] = indicator << 6 | 0x24;
            Ok(measured(&packet, NOW, NOW).ok_or("not a reply")??.leap)
        };
        assert_eq!(leap(0)?, None);
        assert_eq!(leap(1)?, Some(Leap::Insert));
        assert_eq!(leap(2)?, Some(Leap::Delete));
        Ok(())
    }

    #[test]
    fn the_selection_spans_what_a_majority_covers() {
        let liar_overlapping = [(0, 10), (0, 10), (9, 20)];
        assert_eq!(select(&liar_overlapping), Some((0, 10)));
        assert_eq!(select(&[(0, 10), (5, 15), (12, 20)]), Some((5, 15)));
        let one_far = [(0, 10), (2, 12), (4, 14), (100, 110)];
        assert_eq!(select(&one_far), Some((4, 10)));
        assert_eq!(select(&[(0, 10), (20, 30)]), None);
        assert_eq!(select(&[(0, 10), (10, 20), (30, 40), (31, 41)]), None);
        assert_eq!(
            select(&[(0, 10), (10, 20), (10, 15), (30, 40)]),
            Some((10, 10))
        );
        assert_eq!(select(&[(3, 3)]), Some((3, 3)));
        assert_eq!(select(&[]), None);
    }

    #[test]
    fn a_range_in_the_gap_between_two_majorities_is_a_falseticker() {
        let ranges = [
            (0, 10),
            (0, 10),
            (9, 21),
            (9, 21),
            (20, 30),
            (20, 30),
            (14, 16),
        ];
        assert_eq!(select(&ranges), Some((9, 21)));
        assert!(!holds_a_majority_point(&ranges, (14, 16)));
        assert!(holds_a_majority_point(&ranges, (0, 10)));
        assert!(holds_a_majority_point(&ranges, (9, 21)));
        assert!(holds_a_majority_point(&ranges, (20, 30)));
    }

    #[test]
    fn each_address_gets_an_equal_share_of_the_time_left() {
        let second = Duration::from_secs(1);
        assert_eq!(share(second, 4), Duration::from_millis(250));
        assert_eq!(share(second, 1), second);
        assert_eq!(share(second, 0), second);
    }

    const SILENT: u16 = 1;
    const REFUSES: u16 = 2;
    const ANSWERS: u16 = 3;
    const UNREACHABLE: u16 = 4;
    const UNSENDABLE: u16 = 5;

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

        fn ask(
            &self,
            ports: &[u16],
            accept: impl FnMut(&[u8]) -> Option<Result<u8, ClockError>>,
        ) -> Result<u8, ClockError> {
            self.ask_with(ports, || Ok(Vec::new()), accept)
        }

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
                    self.simulation.pass(Duration::from_millis(100));
                    let Some(byte) = reply.first_mut() else {
                        return Ok(0);
                    };
                    *byte = self.replies.get();
                    self.replies.set(*byte + 1);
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
        reply.first().map(|&byte| Ok(byte))
    }

    fn timed_out(asked: Result<u8, ClockError>) -> bool {
        matches!(asked, Err(ClockError::Io(failed)) if failed.kind() == io::ErrorKind::TimedOut)
    }

    fn ms(millis: u64) -> Duration {
        Duration::from_millis(millis)
    }

    #[test]
    fn a_silent_address_gives_the_next_its_share_of_the_time() -> TestResult {
        let simulation = Simulation::new();
        assert_eq!(simulation.ask(&[SILENT, ANSWERS], first)?, 0);
        assert_eq!(simulation.waits(), [(SILENT, ms(500)), (ANSWERS, ms(500))]);
        Ok(())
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
    fn an_address_that_refuses_gives_way_at_once() -> TestResult {
        let simulation = Simulation::new();
        assert_eq!(simulation.ask(&[REFUSES, ANSWERS], first)?, 0);
        assert_eq!(
            simulation.waits(),
            [(REFUSES, ms(500)), (ANSWERS, ms(1_000))]
        );
        Ok(())
    }

    #[test]
    fn an_address_that_cant_be_reached_or_sent_to_gives_way() -> TestResult {
        let simulation = Simulation::new();
        let ports = [UNREACHABLE, UNSENDABLE, ANSWERS];
        assert_eq!(simulation.ask(&ports, first)?, 0);
        assert_eq!(simulation.waits(), [(ANSWERS, ms(1_000))]);
        let failed = Simulation::new().ask(&[UNSENDABLE], first);
        assert!(
            matches!(failed, Err(ClockError::Io(failed)) if failed.kind() == io::ErrorKind::BrokenPipe)
        );
        Ok(())
    }

    #[test]
    fn a_reply_passed_over_leaves_the_time_left_for_the_next() -> TestResult {
        let simulation = Simulation::new();
        let after_the_first = |reply: &[u8]| {
            reply
                .first()
                .filter(|&&byte| byte > 0)
                .map(|&byte| Ok(byte))
        };
        assert_eq!(simulation.ask(&[ANSWERS], after_the_first)?, 1);
        assert_eq!(
            simulation.waits(),
            [(ANSWERS, ms(1_000)), (ANSWERS, ms(900))]
        );
        Ok(())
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
        assert_eq!(
            answer.aged(moment(52_000_000_000, 3_000_000_000, 3)),
            Sample {
                offset: -3,
                bound: 7 + 1_000_000,
            }
        );
        assert_eq!(
            answer.aged(moment(50_000_000_000, 1_000_000_000, 0)).bound,
            7
        );
        assert_eq!(answer.aged(moment(49_000_000_000, 0, 0)).bound, 7);
    }

    #[test]
    fn an_answer_moves_actual_time_with_the_monotonic_clock_across_a_step() {
        let answer = Answer {
            sample: Sample {
                offset: 10,
                bound: 7,
            },
            leap: None,
            at: moment(50_000_000_000, 1_000_000_000, 0),
        };
        let aged = answer.aged(moment(51_050_000_000, 2_000_000_000, 0));
        assert_eq!(aged.offset, 10 - 50_000_000);
        let aged = answer.aged(moment(50_950_000_000, 2_000_000_000, 0));
        assert_eq!(aged.offset, 10 + 50_000_000);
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
    fn servers_vote_on_their_answers_moved_to_one_moment() -> TestResult {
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
        let replies = vec![
            reply(0, moment(wall, 0, 0)),
            reply(0, moment(wall, 0, 0)),
            reply(-50 * ms as i64, moment(wall + 50 * ms, 0, 0)),
        ];
        let servers = Servers::new(["a", "b", "c"]);
        let mut peers: Vec<Peer> = (0..3).map(|_| Peer::default()).collect();
        let mut asked: Vec<_> = servers
            .list
            .iter()
            .zip(&mut peers)
            .map(|(server, peer)| Asked { server, peer })
            .collect();
        let mut report = SyncReport::default();
        let stamped = moment(wall + 50 * ms, 0, 0);
        let sample = agree(&mut asked, replies, 0, stamped, &mut report);
        assert!(report.falsetickers.is_empty(), "{report:?}");
        assert_eq!(sample?.offset, -50 * ms as i64);
        Ok(())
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

    fn unix(seconds: u64) -> u64 {
        seconds * 1_000_000_000
    }

    #[test]
    fn a_leap_second_falls_at_the_end_of_the_month() {
        assert_eq!(end_of_month(unix(1_797_336_000)), unix(1_798_761_600));
        assert_eq!(end_of_month(unix(1_782_863_999)), unix(1_782_864_000));
        assert_eq!(end_of_month(unix(1_782_864_000)), unix(1_785_542_400));
        assert_eq!(end_of_month(unix(1_835_395_200)), unix(1_835_481_600));
        assert_eq!(end_of_month(unix(1_772_240_400)), unix(1_772_323_200));
        assert_eq!(end_of_month(0), unix(2_678_400));
        assert_eq!(end_of_month(unix(4_107_478_800)), unix(4_107_542_400));
        assert_eq!(end_of_month(unix(951_804_000)), unix(951_868_800));
        assert_eq!(end_of_month(unix(4_102_444_799)), unix(4_102_444_800));
        assert_eq!(end_of_month(unix(1_799_971_200)), unix(1_801_440_000));
        assert_eq!(end_of_month(unix(4_108_752_000)), unix(4_110_220_800));
        assert_eq!(end_of_month(unix(4_133_937_600)), unix(4_133_980_800));
        assert_eq!(end_of_month(unix(4_107_585_600)), unix(4_110_220_800));
        assert_eq!(end_of_month(unix(13_574_606_400)), unix(13_574_649_600));
    }

    #[test]
    fn a_leap_second_is_noted_only_on_the_last_day_of_its_month() {
        let month_end = 1_798_761_600;
        let taken_at = |seconds, bound| Taken {
            sample: Sample { offset: 0, bound },
            at: moment(unix(seconds), 0, 0),
        };
        let last_day = taken_at(month_end - 3_600, 0);
        assert_eq!(leap_at(&[], last_day), None);
        let inserted = LeapSecond::of_kinds(unix(month_end), &[Leap::Insert]);
        let deleted = LeapSecond::of_kinds(unix(month_end), &[Leap::Delete]);
        assert_eq!(leap_at(&[Leap::Insert], last_day), inserted);
        assert_eq!(leap_at(&[Leap::Delete], last_day), deleted);
        let a_day_out = taken_at(month_end - 86_400, 0);
        assert_eq!(leap_at(&[Leap::Insert], a_day_out), inserted);
        let earlier = taken_at(month_end - 86_401, 0);
        assert_eq!(leap_at(&[Leap::Insert], earlier), None);
        let next_month = taken_at(month_end + 1, 0);
        assert_eq!(leap_at(&[Leap::Insert], next_month), None);
        let straddling = taken_at(month_end + 1, 2 * SECOND);
        assert_eq!(leap_at(&[Leap::Insert], straddling), inserted);
        let repeated = taken_at(month_end - 1, 0);
        assert_eq!(leap_at(&[Leap::Insert], repeated), inserted);
        assert_eq!(leap_at(&[Leap::Delete], repeated), None);
        let both = leap_at(&[Leap::Delete, Leap::Insert], last_day);
        assert_eq!(
            both.map(|leap| leap.last_second()),
            Some(Nanos(unix(month_end - 1)))
        );
        assert!(leap_at(&[Leap::Delete, Leap::Insert], repeated).is_some());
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
    fn an_authenticated_rate_kiss_stretches_the_poll_to_2_to_the_17_seconds() {
        let mut schedule = Schedule::default();
        for _ in 0..20 {
            schedule.kissed(*b"RATE", 0, true);
        }
        assert_eq!(schedule.poll, 131_072 * 1_000_000_000);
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
        assert!(!nak(&header[..47], NOW, &[4; 32]));
        let mut malformed = header.to_vec();
        malformed.extend([0, 1, 0, 3]);
        assert!(!nak(&malformed, NOW, &[4; 32]));
        for (at, byte) in [(0, 0xe3), (1, 2), (12, b'X')] {
            let mut other = with([4; 32]);
            if let Some(changed) = other.get_mut(at) {
                *changed = byte;
            }
            assert!(!nak(&other, NOW, &[4; 32]), "{at}");
        }
    }

    #[test]
    fn a_bad_reply_is_refused() -> TestResult {
        let good = reply(NOW, NOW, NOW);
        let refused = |packet: &[u8], why: &str| {
            let measured = measured(packet, NOW, NOW);
            assert!(
                matches!(measured, Some(Err(ClockError::Reply(reason))) if reason == why),
                "{measured:?}"
            );
        };
        let mut alarm = good;
        alarm[0] = 0xe4;
        refused(&alarm, "the server isn't synchronized");
        let mut unsynced = good;
        unsynced[1] = 16;
        refused(&unsynced, "the server isn't synchronized");
        let mut stratum_15 = good;
        stratum_15[1] = 15;
        assert!(measured(&stratum_15, NOW, NOW).is_some_and(|answer| answer.is_ok()));
        let far = measured(&reply(NOW, 0, 0), NOW, u64::MAX);
        assert!(
            matches!(far, Some(Err(ClockError::Reply("offset out of range")))),
            "{far:?}"
        );
        Ok(())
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
    fn a_sample_between_two_points_is_their_middle_and_half_the_width() {
        let sample = |offset, bound| Sample { offset, bound };
        assert_eq!(sample_between(80, 160), sample(120, 40));
        assert_eq!(sample_between(5, 5), sample(5, 0));
        assert_eq!(sample_between(-3, 0), sample(-2, 2));
    }
}
