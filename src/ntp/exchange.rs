use std::{
    io,
    net::{Ipv4Addr, Ipv6Addr, SocketAddr, UdpSocket},
    sync::Arc,
    time::{Duration, Instant},
};

use rustls::ClientConfig;

use super::packet::{Answer, Header, PACKET, UNSENT, answer, authenticated};
use crate::{
    ClockError, Moment, NtsError, TimeSource,
    nts::{self, Association},
    servers::Server,
};

const MAX_REPLY: usize = u16::MAX as usize;

#[derive(Debug)]
pub(super) struct Reply {
    pub(super) result: Result<Answer, ClockError>,
    pub(super) authenticated: bool,
}

impl Reply {
    pub(super) fn unauthenticated(result: Result<Answer, ClockError>) -> Self {
        Self {
            result,
            authenticated: false,
        }
    }
}

fn received(sent: Moment, time: &impl TimeSource) -> u64 {
    let received = time.moment();
    // The moment's unslewed time may be short by its uncertainty, and an early
    // T4 would shorten the round trip the bound covers.
    let elapsed = received
        .unslewed
        .saturating_add(received.uncertainty)
        .saturating_sub(sent.unslewed);
    sent.wall.saturating_add(elapsed)
}

pub(super) trait Exchange {
    type Accepted;

    fn request(&mut self) -> Result<Vec<u8>, ClockError>;

    fn accept(&mut self, reply: &[u8]) -> Option<Result<Self::Accepted, ClockError>>;
}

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

pub(crate) fn connected(server: SocketAddr) -> io::Result<UdpSocket> {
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

fn ask<S: Datagrams, E: Exchange>(
    addresses: &[SocketAddr],
    deadline: Instant,
    now: impl Fn() -> Instant,
    mut connect: impl FnMut(SocketAddr) -> io::Result<S>,
    exchange: &mut E,
) -> Result<E::Accepted, ClockError> {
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
        if let Err(error) = socket.send(&exchange.request()?) {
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
                    if let Some(result) =
                        reply.get(..length).and_then(|reply| exchange.accept(reply))
                    {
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

struct Plain<'t, T> {
    time: &'t T,
    sent: Moment,
}

impl<T: TimeSource> Exchange for Plain<'_, T> {
    type Accepted = Reply;

    fn request(&mut self) -> Result<Vec<u8>, ClockError> {
        self.sent = self.time.moment();
        Ok(Header::request(self.sent.wall).to_vec())
    }

    fn accept(&mut self, reply: &[u8]) -> Option<Result<Reply, ClockError>> {
        let result = answer(reply, self.sent, received(self.sent, self.time))?;
        Some(Ok(Reply::unauthenticated(result)))
    }
}

pub(super) fn query(server: &Server, time: &impl TimeSource) -> Reply {
    let deadline = Instant::now() + server.timeout;
    server
        .lookups
        .resolve_by(&server.name, deadline)
        .and_then(|addresses| {
            let mut plain = Plain { time, sent: UNSENT };
            ask(&addresses, deadline, Instant::now, connected, &mut plain)
        })
        .unwrap_or_else(|failed| Reply::unauthenticated(Err(failed)))
}

pub(super) fn query_nts(
    server: &Server,
    tls: &Arc<ClientConfig>,
    association: Option<Association>,
    time: &impl TimeSource,
) -> (Reply, Option<Association>) {
    let association = match association.filter(|association| !association.cookies.is_empty()) {
        Some(association) => association,
        None => match nts::exchange(&server.name, &server.lookups, tls) {
            Ok(association) => association,
            Err(failed) => return (Reply::unauthenticated(Err(failed)), None),
        },
    };
    let mut association = association;
    let reply = ask_nts(&mut association, server, time)
        .unwrap_or_else(|failed| Reply::unauthenticated(Err(failed)));
    (reply, Some(association))
}

struct Authenticated<'a, T> {
    association: &'a mut Association,
    time: &'a T,
    sent: Moment,
    unique: [u8; 32],
}

impl<T: TimeSource> Exchange for Authenticated<'_, T> {
    type Accepted = Reply;

    fn request(&mut self) -> Result<Vec<u8>, ClockError> {
        let moment = self.time.moment();
        let unique = nts::random()?;
        let nonce = nts::random()?;
        let packet = self
            .association
            .request(Header::request(moment.wall), unique, nonce)?;
        self.sent = moment;
        self.unique = unique;
        Ok(packet)
    }

    fn accept(&mut self, reply: &[u8]) -> Option<Result<Reply, ClockError>> {
        let sent = self.sent;
        if let Some(header) = self.association.verify(reply, &self.unique) {
            return Some(Ok(Reply {
                result: authenticated(header, sent, received(sent, self.time)),
                authenticated: true,
            }));
        }
        if nak(reply, sent.wall, &self.unique) {
            self.association.cookies.clear();
            return Some(Err(NtsError::Nak.into()));
        }
        None
    }
}

fn ask_nts(
    association: &mut Association,
    server: &Server,
    time: &impl TimeSource,
) -> Result<Reply, ClockError> {
    let deadline = Instant::now() + server.timeout;
    let addresses = server.lookups.resolve_by(&association.server, deadline)?;
    let mut authenticated = Authenticated {
        association,
        time,
        sent: UNSENT,
        unique: [0; 32],
    };
    ask(
        &addresses,
        deadline,
        Instant::now,
        connected,
        &mut authenticated,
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

#[cfg(test)]
mod tests {
    use std::{
        cell::{Cell, RefCell},
        sync::atomic::{AtomicU64, Ordering},
    };

    use super::*;
    use crate::ntp::fixtures::{NOW, TestResult, reply};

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
            let mut scripted = Scripted { packet, accept };
            ask(&addresses, deadline, || self.now(), connect, &mut scripted)
        }
    }

    struct Scripted<P, A> {
        packet: P,
        accept: A,
    }

    impl<P, A> Exchange for Scripted<P, A>
    where
        P: FnMut() -> Result<Vec<u8>, ClockError>,
        A: FnMut(&[u8]) -> Option<Result<u8, ClockError>>,
    {
        type Accepted = u8;

        fn request(&mut self) -> Result<Vec<u8>, ClockError> {
            (self.packet)()
        }

        fn accept(&mut self, reply: &[u8]) -> Option<Result<u8, ClockError>> {
            (self.accept)(reply)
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

    #[test]
    fn a_reply_comes_on_the_system_clock_as_it_read_at_the_request() {
        let time = crate::ManualTime::new(50_000_000_000);
        let sent = time.moment();
        time.advance_slewed(Duration::from_millis(30), Duration::from_millis(27));
        time.step(-1_000_000_000);
        assert_eq!(received(sent, &time), 50_030_000_000);
    }

    // Preempted inside each composed read of the unslewed clock: it comes out
    // short by the 5 ms the monotonic clock shows passing around it.
    struct Preempted(AtomicU64);

    impl TimeSource for Preempted {
        fn wall(&self) -> u64 {
            0
        }

        fn monotonic(&self) -> u64 {
            let read = self.0.fetch_add(1, Ordering::SeqCst);
            read / 2 * 100_000_000 + read % 2 * 5_000_000
        }

        fn unslewed(&self) -> u64 {
            25_000_000
        }
    }

    #[test]
    fn a_reply_is_never_received_before_it_came() {
        let sent = Moment {
            wall: 50_000_000_000,
            monotonic: 0,
            unslewed: 0,
            uncertainty: 0,
        };
        let received = received(sent, &Preempted(AtomicU64::new(0)));
        assert!(received >= 50_030_000_000, "{received}");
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
}
