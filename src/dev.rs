//! A counter, for a single process.

use std::{
    future::{self, Future},
    sync::atomic::{AtomicU64, Ordering},
};

use crate::{Clock, ClockFault, Nanos, Reading, wall};

/// A clock with no uncertainty: each reading is one nanosecond past the
/// last, with `earliest` equal to `latest`, so a wait never sleeps. It
/// counts readings rather than following real time. A process that
/// restarts starts the counter after the latest time it handed out, so it
/// never reads one twice. At `u64::MAX` it stops, and reads that from then
/// on.
#[derive(Debug, Default)]
pub struct DevClock {
    last: AtomicU64,
}

impl DevClock {
    /// A clock whose first reading is one past `last`.
    pub fn starting_after(last: Nanos) -> Self {
        Self {
            last: AtomicU64::new(last.0),
        }
    }
}

impl Clock for DevClock {
    fn now(&self) -> Result<Reading, ClockFault> {
        // One atomic is all the order a counter needs.
        let last = self
            .last
            .update(Ordering::Relaxed, Ordering::Relaxed, |last| {
                last.saturating_add(1)
            });
        wall::reading(last.saturating_add(1), 0)
    }

    fn wait(&self, until: Nanos) -> impl Future<Output = Result<(), ClockFault>> + Send {
        self.last.fetch_max(until.0, Ordering::Relaxed);
        future::ready(Ok(()))
    }
}
