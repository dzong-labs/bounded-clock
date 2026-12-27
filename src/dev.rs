use std::{
    future::{self, Future},
    sync::atomic::{AtomicU64, Ordering},
};

use crate::{Clock, ClockFault, Nanos, Reading};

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
        let at = Nanos(last.saturating_add(1));
        Ok(Reading {
            earliest: at,
            latest: at,
        })
    }

    fn wait(&self, reading: Reading) -> impl Future<Output = Result<(), ClockFault>> + Send {
        self.last.fetch_max(reading.latest.0, Ordering::Relaxed);
        future::ready(Ok(()))
    }
}
