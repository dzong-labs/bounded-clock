use std::{future::Future, time::Duration};

use crate::{Clock, ClockFault, Nanos, Reading};

#[cfg(target_os = "linux")]
use crate::LinuxClock;
use crate::{ClockError, ClockStatus, NtpClock, Servers, wall};

#[derive(Debug)]
#[non_exhaustive]
pub enum Mode {
    Chrony { fallback: Option<Servers> },
}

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
    pub fn detect(mode: Mode) -> Result<Self, ClockError> {
        let Mode::Chrony { fallback } = mode;
        #[cfg(target_os = "linux")]
        let unavailable = match LinuxClock::detect() {
            Ok(clock) => return Ok(Self::Linux(clock)),
            Err(error) => error,
        };
        #[cfg(not(target_os = "linux"))]
        let unavailable = ClockError::NotLinux;
        match fallback {
            Some(servers) => NtpClock::sync(servers).map(Self::Ntp),
            None => Err(unavailable),
        }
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
            Self::Linux(clock) => clock.refresh(),
            Self::Ntp(clock) => clock.resync(),
        }
    }

    pub fn refresh_interval(&self) -> Duration {
        match self {
            #[cfg(target_os = "linux")]
            Self::Linux(clock) => clock.refresh_interval(),
            Self::Ntp(_) => crate::POLL,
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
