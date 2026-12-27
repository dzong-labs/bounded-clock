use std::future::Future;

use crate::{Clock, ClockFault, Reading};
use tokio::sync::watch;

#[derive(Debug)]
pub struct ManualClock {
    state: watch::Sender<Result<Reading, ClockFault>>,
}

impl ManualClock {
    pub fn new(reading: Reading) -> Self {
        Self {
            state: watch::Sender::new(Ok(reading)),
        }
    }

    pub fn set(&self, reading: Reading) {
        self.state.send_modify(|state| *state = Ok(reading));
    }

    pub fn fault(&self, fault: ClockFault) {
        self.state.send_modify(|state| *state = Err(fault));
    }
}

impl Clock for ManualClock {
    fn now(&self) -> Result<Reading, ClockFault> {
        *self.state.borrow()
    }

    fn wait(&self, reading: Reading) -> impl Future<Output = Result<(), ClockFault>> + Send {
        let mut state = self.state.subscribe();
        async move {
            let done = |now: &Result<Reading, ClockFault>| match now {
                Ok(now) => now.earliest > reading.latest,
                Err(_) => true,
            };
            state
                .wait_for(done)
                .await
                .map_or(Err(ClockFault::Unsynchronized), |now| now.map(|_| ()))
        }
    }
}
