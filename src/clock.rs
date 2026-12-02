//! The clock's port: a reading that bounds true time, and a wait until a
//! time is certainly past.
//!
//! A [`Clock`] never knows true time, only a [`Reading`] that brackets it.
//! A caller that stamps an event with the reading's `latest`, and acts only
//! once [`Clock::wait`] on that stamp has resolved, knows that an event
//! starting after it then reads a later `latest`, on any clock whose
//! reading also contains true time.
//!
//! A clock that finds its bound can't be trusted reports a [`ClockFault`]
//! instead of a reading.

use std::future::Future;

/// A time, in nanoseconds since the Unix epoch. A `u64` of them reaches
/// past the year 2500.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct Nanos(pub u64);

/// One reading of the clock, which brackets true time.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Reading {
    /// True time is certainly past this.
    pub earliest: Nanos,
    /// True time is not yet past this.
    pub latest: Nanos,
}

impl Reading {
    /// Nanoseconds from `earliest` to `latest`: how long a wait on
    /// `latest` takes, about.
    pub fn width(self) -> u64 {
        self.latest.0.saturating_sub(self.earliest.0)
    }
}

/// Why a clock can't give a reading it trusts.
#[derive(Clone, Copy, PartialEq, Eq, Debug, thiserror::Error)]
pub enum ClockFault {
    /// The system clock stepped `by` nanoseconds against the monotonic
    /// clock, as when a virtual machine is paused or moved.
    #[error("the system clock jumped by {by} ns")]
    Jumped { by: i64 },
    /// A new sample doesn't overlap the earlier ones, so the clock drifted
    /// faster than its allowance.
    #[error("the clock drifted faster than its allowance")]
    Drifted,
    /// The clock isn't synchronized, or its bound grew past the most a
    /// wait should take.
    #[error("the clock isn't synchronized")]
    Unsynchronized,
}

/// A clock whose readings bound true time.
pub trait Clock {
    /// A reading that brackets true time.
    fn now(&self) -> Result<Reading, ClockFault>;

    /// Resolves once the clock's `earliest` time is past `until`, so true
    /// time is certainly past it, or with the fault that stopped the wait.
    fn wait(&self, until: Nanos) -> impl Future<Output = Result<(), ClockFault>> + Send;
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
