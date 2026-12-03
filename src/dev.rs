use std::{
    future::{self, Future},
    sync::atomic::{AtomicU64, Ordering},
};

use crate::{Clock, ClockFault, Nanos, Reading, wall};

#[derive(Debug, Default)]
pub struct DevClock {
    last: AtomicU64,
}

impl DevClock {
    pub fn starting_after(last: Nanos) -> Self {
        Self {
            last: AtomicU64::new(last.0),
        }
    }
}

impl Clock for DevClock {
    fn now(&self) -> Result<Reading, ClockFault> {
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
