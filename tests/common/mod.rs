use std::{sync::Arc, thread};

use bounded_clock::{ClockError, ManualTime, Nanos, NtpClock, Reading, Servers};

pub type TestResult<T = ()> = Result<T, Box<dyn std::error::Error + Send + Sync>>;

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

pub const PRECISION: u8 = (-20i8).to_be_bytes()[0];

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
