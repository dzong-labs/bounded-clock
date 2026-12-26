use std::{
    collections::BTreeMap,
    io,
    net::SocketAddr,
    sync::{
        Arc,
        atomic::{AtomicU16, Ordering},
    },
    thread,
    time::Duration,
};

use bounded_clock::{
    Arrival, ClockError, ManualTime, Nanos, Network, NtpClock, Peer, Reading, Servers,
};
use parking_lot::Mutex;

pub type TestResult<T = ()> = Result<T, Box<dyn std::error::Error + Send + Sync>>;

type Connect = dyn Fn() -> io::Result<Peer> + Send + Sync;

#[derive(Clone)]
enum Host {
    Udp(Arc<Mutex<Peer>>),
    #[allow(dead_code, reason = "only the NTS tests connect")]
    Tcp(Arc<Connect>),
}

static HOSTS: Mutex<BTreeMap<SocketAddr, Host>> = Mutex::new(BTreeMap::new());

pub fn address() -> SocketAddr {
    static NEXT: AtomicU16 = AtomicU16::new(1);
    SocketAddr::from(([192, 0, 2, 1], NEXT.fetch_add(1, Ordering::SeqCst)))
}

fn hosting(host: Host) -> SocketAddr {
    let address = address();
    HOSTS.lock().insert(address, host);
    address
}

pub fn udp(receive: impl FnMut(&[u8]) -> io::Result<Vec<Arrival>> + Send + 'static) -> SocketAddr {
    hosting(Host::Udp(Arc::new(Mutex::new(Box::new(receive)))))
}

#[allow(dead_code, reason = "only the NTS tests connect")]
pub fn tcp(connect: impl Fn() -> io::Result<Peer> + Send + Sync + 'static) -> SocketAddr {
    hosting(Host::Tcp(Arc::new(connect)))
}

pub fn at_once(packet: impl Into<Vec<u8>>) -> Arrival {
    (Duration::ZERO, Ok(packet.into()))
}

/// As from a port nothing listens on.
pub fn refused() -> Vec<Arrival> {
    vec![(Duration::ZERO, Err(io::ErrorKind::ConnectionRefused.into()))]
}

#[derive(Default)]
pub struct Hosts {
    pub hanging: Option<&'static str>,
}

impl Network for Hosts {
    fn datagram(&self, server: SocketAddr, request: &[u8]) -> io::Result<Vec<Arrival>> {
        let host = HOSTS.lock().get(&server).cloned();
        match host {
            Some(Host::Udp(receive)) => (receive.lock())(request),
            _ => Ok(refused()),
        }
    }

    fn connect(&self, server: SocketAddr) -> io::Result<Peer> {
        let host = HOSTS.lock().get(&server).cloned();
        match host {
            Some(Host::Tcp(connect)) => connect(),
            _ => Err(io::ErrorKind::ConnectionRefused.into()),
        }
    }

    fn hangs(&self, name: &str) -> bool {
        self.hanging == Some(name)
    }
}

pub fn background(run: impl FnOnce() -> TestResult + Send + 'static) {
    thread::spawn(move || {
        if let Err(failed) = run() {
            eprintln!("a test server stopped: {failed}");
        }
    });
}

pub const SECOND: u64 = 1_000_000_000;

// 2026-10-08, on a whole second so that NTP's fractions convert exactly.
pub const START: u64 = 1_791_417_600 * SECOND;

pub fn time() -> Arc<ManualTime> {
    Arc::new(ManualTime::new(START))
}

pub fn primed(servers: Servers) -> Result<NtpClock<Arc<ManualTime>>, ClockError> {
    NtpClock::prime_with(servers, time())
}

const PRECISION: u8 = (-20i8).to_be_bytes()[0];

pub const DISPERSION: u64 = 9_994_507 + 954;

// The dispersion, and a nanosecond for the NTP fraction's rounding.
const BOUND: u64 = DISPERSION + 1;

pub fn at(earliest: u64, latest: u64) -> Reading {
    Reading {
        earliest: Nanos(earliest),
        latest: Nanos(latest),
    }
}

pub fn around(middle: u64) -> Reading {
    at(middle - BOUND, middle + BOUND)
}

#[derive(Clone, Copy)]
pub enum Answer {
    Ahead(i32),
    Kiss(&'static [u8; 4]),
    #[allow(dead_code, reason = "only the clock tests announce a leap")]
    Leap(u8),
    #[allow(dead_code, reason = "only the clock tests answer off by nanoseconds")]
    Off(i64),
}

pub fn reply(request: &[u8; 48], answer: Answer) -> [u8; 48] {
    let sent = transmitted(request);
    let mut reply = [0; 48];
    reply[0] = 0x24;
    reply[1] = 2;
    reply[3] = PRECISION;
    reply[8..12].copy_from_slice(&655u32.to_be_bytes());
    reply[24..32].copy_from_slice(&request[40..48]);
    let mut now = sent;
    match answer {
        Answer::Ahead(seconds) => {
            now = sent.wrapping_add_signed(i64::from(seconds) << 32);
        }
        Answer::Kiss(code) => {
            reply[0] = 0xe4;
            reply[1] = 0;
            reply[12..16].copy_from_slice(code);
        }
        Answer::Leap(indicator) => reply[0] |= indicator << 6,
        Answer::Off(nanos) => {
            let fraction = (i128::from(nanos) << 32) / i128::from(SECOND);
            now = sent.wrapping_add_signed(fraction as i64);
        }
    }
    reply[32..40].copy_from_slice(&now.to_be_bytes());
    reply[40..48].copy_from_slice(&now.to_be_bytes());
    reply
}

fn transmitted(request: &[u8; 48]) -> u64 {
    let [.., a, b, c, d, e, f, g, h] = *request;
    u64::from_be_bytes([a, b, c, d, e, f, g, h])
}
