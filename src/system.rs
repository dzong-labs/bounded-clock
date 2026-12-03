use std::future::Future;

use crate::{Clock, ClockFault, Nanos, Reading};

#[cfg(target_os = "linux")]
use crate::LinuxClock;
use crate::{ClockError, ClockStatus, NtpClock, Servers, wall};

#[derive(Debug)]
#[cfg_attr(
    target_os = "linux",
    expect(
        clippy::large_enum_variant,
        reason = "one per process, made once and never moved on a hot path"
    )
)]
pub enum SystemClock {
    #[cfg(target_os = "linux")]
    Linux(LinuxClock),
    Ntp(NtpClock),
}

impl SystemClock {
    pub fn detect(servers: Servers) -> Result<Self, ClockError> {
        #[cfg(target_os = "linux")]
        if let Some(clock) = LinuxClock::detect() {
            return Ok(Self::Linux(clock));
        }
        NtpClock::sync(servers).map(Self::Ntp)
    }

    pub fn status(&self) -> ClockStatus {
        match self {
            #[cfg(target_os = "linux")]
            Self::Linux(clock) => clock.status(),
            Self::Ntp(clock) => clock.status(),
        }
    }

    pub fn refresh(&self) -> Result<(), ClockError> {
        match self {
            #[cfg(target_os = "linux")]
            Self::Linux(_) => Ok(()),
            Self::Ntp(clock) => clock.resync(),
        }
    }
}

impl Clock for SystemClock {
    fn now(&self) -> Result<Reading, ClockFault> {
        match self {
            #[cfg(target_os = "linux")]
            Self::Linux(clock) => clock.now(),
            Self::Ntp(clock) => clock.now(),
        }
    }

    fn wait(&self, until: Nanos) -> impl Future<Output = Result<(), ClockFault>> + Send {
        wall::wait(self, until)
    }
}
