use std::future::Future;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct Nanos(pub u64);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Reading {
    pub earliest: Nanos,
    pub latest: Nanos,
}

impl Reading {
    pub fn width(self) -> u64 {
        self.latest.0.saturating_sub(self.earliest.0)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, thiserror::Error)]
pub enum ClockFault {
    #[error("the system clock jumped by {by} ns")]
    Jumped { by: i64 },
    #[error("the clock drifted faster than its allowance")]
    Drifted,
    #[error("the clock isn't synchronized")]
    Unsynchronized,
    #[error("the clock reads {by} ns short of the earliest time it gave")]
    Regressed { by: u64 },
}

#[cfg(test)]
pub(crate) fn span(earliest: u64, latest: u64) -> Reading {
    Reading {
        earliest: Nanos(earliest),
        latest: Nanos(latest),
    }
}

pub trait Clock {
    fn now(&self) -> Result<Reading, ClockFault>;

    /// On `NtpClock` it needs a tokio runtime with timers enabled, and panics
    /// without one.
    fn wait(&self, reading: Reading) -> impl Future<Output = Result<(), ClockFault>> + Send;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_readings_width_is_latest_less_earliest() {
        let reading = Reading {
            earliest: Nanos(5),
            latest: Nanos(9),
        };
        assert_eq!(reading.width(), 4);
        let point = Reading {
            earliest: Nanos(7),
            latest: Nanos(7),
        };
        assert_eq!(point.width(), 0);
    }
}
