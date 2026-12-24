use std::{future::Future, time::Duration};

use crate::{Clock, ClockFault, Nanos, Reading};

use crate::{ClockError, ClockStatus, NtpClock, Servers, wall};
#[cfg(target_os = "linux")]
use crate::{CrossCheckClock, LinuxClock, OsTime};

#[derive(Debug)]
#[non_exhaustive]
pub enum Mode {
    Chrony { fallback: Option<Servers> },
    CrossCheck(Servers),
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
    #[cfg(target_os = "linux")]
    CrossCheck(CrossCheckClock),
    Ntp(NtpClock),
}

impl SystemClock {
    pub fn detect(mode: Mode) -> Result<Self, ClockError> {
        match mode {
            Mode::Chrony { fallback } => Self::chrony(fallback),
            Mode::CrossCheck(servers) => Self::cross_check(servers),
        }
    }

    fn cross_check(servers: Servers) -> Result<Self, ClockError> {
        #[cfg(target_os = "linux")]
        if let Ok(primary) = LinuxClock::detect() {
            return CrossCheckClock::over(primary, servers, OsTime).map(Self::CrossCheck);
        }
        NtpClock::sync(servers).map(Self::Ntp)
    }

    fn chrony(fallback: Option<Servers>) -> Result<Self, ClockError> {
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
            #[cfg(target_os = "linux")]
            Self::CrossCheck(clock) => clock.status(),
            Self::Ntp(clock) => clock.status(),
        }
    }

    pub fn refresh(&self) -> Result<(), ClockError> {
        match self {
            #[cfg(target_os = "linux")]
            Self::Linux(clock) => clock.refresh(),
            #[cfg(target_os = "linux")]
            Self::CrossCheck(clock) => clock.refresh(),
            Self::Ntp(clock) => clock.resync(),
        }
    }

    pub fn refresh_interval(&self) -> Duration {
        match self {
            #[cfg(target_os = "linux")]
            Self::Linux(clock) => clock.refresh_interval(),
            #[cfg(target_os = "linux")]
            Self::CrossCheck(clock) => clock.refresh_interval(),
            Self::Ntp(_) => crate::POLL,
        }
    }
}

impl Clock for SystemClock {
    fn now(&self) -> Result<Reading, ClockFault> {
        match self {
            #[cfg(target_os = "linux")]
            Self::Linux(clock) => clock.now(),
            #[cfg(target_os = "linux")]
            Self::CrossCheck(clock) => clock.now(),
            Self::Ntp(clock) => clock.now(),
        }
    }

    fn wait(&self, until: Nanos) -> impl Future<Output = Result<(), ClockFault>> + Send {
        wall::wait(self, until)
    }
}
