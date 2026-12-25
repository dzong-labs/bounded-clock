use std::{
    sync::atomic::{AtomicU64, Ordering},
    time::Duration,
};

use crate::{ClockFault, Reading};

use crate::{Drift, SyncReport};

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct FaultCounts {
    pub jumped: u64,
    pub drifted: u64,
    pub unsynchronized: u64,
    pub regressed: u64,
}

/// The side of a cross-checked clock that faulted, leaving the other's reading
/// served with nothing to check it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Unchecked {
    Kernel(ClockFault),
    Ntp(ClockFault),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ClockStatus {
    pub width: Option<u64>,
    pub fault: Option<ClockFault>,
    pub faults: FaultCounts,
    pub since_sample: Option<Duration>,
    pub failed_syncs: u64,
    pub last_sync: Option<SyncReport>,
    pub drift: Option<Drift>,
    /// The steps of the system clock a `LinuxClock` still carries, in
    /// nanoseconds. A suspend counts as more than 1 s, however long it was.
    pub carried: Option<u64>,
    pub chrony_unreachable: Option<Duration>,
    pub unchecked: Option<Unchecked>,
}

impl ClockStatus {
    pub(crate) fn of(reading: Result<Reading, ClockFault>, faults: FaultCounts) -> Self {
        Self {
            width: reading.ok().map(Reading::width),
            fault: reading.err(),
            faults,
            since_sample: None,
            failed_syncs: 0,
            last_sync: None,
            drift: None,
            carried: None,
            chrony_unreachable: None,
            unchecked: None,
        }
    }
}

#[derive(Debug, Default)]
pub(crate) struct Faults {
    jumped: AtomicU64,
    drifted: AtomicU64,
    unsynchronized: AtomicU64,
    regressed: AtomicU64,
}

impl Faults {
    pub(crate) fn record<T>(&self, result: Result<T, ClockFault>) -> Result<T, ClockFault> {
        if let Err(fault) = &result {
            let counter = match fault {
                ClockFault::Jumped { .. } => &self.jumped,
                ClockFault::Drifted => &self.drifted,
                ClockFault::Unsynchronized => &self.unsynchronized,
                ClockFault::Regressed { .. } => &self.regressed,
            };
            counter.fetch_add(1, Ordering::Relaxed);
        }
        result
    }

    pub(crate) fn counts(&self) -> FaultCounts {
        FaultCounts {
            jumped: self.jumped.load(Ordering::Relaxed),
            drifted: self.drifted.load(Ordering::Relaxed),
            unsynchronized: self.unsynchronized.load(Ordering::Relaxed),
            regressed: self.regressed.load(Ordering::Relaxed),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::clock::span;

    #[test]
    fn each_fault_is_counted_by_its_kind() {
        let faults = Faults::default();
        let fault = |fault| faults.record::<()>(Err(fault));
        assert!(fault(ClockFault::Jumped { by: 1 }).is_err());
        assert!(fault(ClockFault::Jumped { by: 2 }).is_err());
        assert!(fault(ClockFault::Drifted).is_err());
        assert!(fault(ClockFault::Unsynchronized).is_err());
        assert!(fault(ClockFault::Regressed { by: 1 }).is_err());
        assert_eq!(faults.record(Ok(7)), Ok(7));
        assert_eq!(
            faults.counts(),
            FaultCounts {
                jumped: 2,
                drifted: 1,
                unsynchronized: 1,
                regressed: 1,
            }
        );
    }

    #[test]
    fn a_status_gives_the_width_or_the_fault() {
        let counts = FaultCounts::default();
        let status = ClockStatus::of(Ok(span(10, 25)), counts);
        assert_eq!((status.width, status.fault), (Some(15), None));
        let status = ClockStatus::of(Err(ClockFault::Drifted), counts);
        assert_eq!(
            (status.width, status.fault),
            (None, Some(ClockFault::Drifted))
        );
    }
}
