#[cfg_attr(not(target_os = "linux"), allow(dead_code))]
mod chrony;
mod clock;
#[cfg_attr(not(target_os = "linux"), allow(dead_code))]
mod crosscheck;
mod dev;
#[cfg(target_os = "linux")]
mod linux;
#[cfg(feature = "test-util")]
mod manual;
mod ntp;
mod nts;
mod refresher;
mod servers;
mod status;
mod system;
mod time;
mod wall;

use std::io;

pub use chrony::ChronyError;
#[cfg(fuzzing)]
pub use chrony::fuzz_reply;
pub use clock::{Clock, ClockFault, Nanos, Reading};
#[cfg(target_os = "linux")]
pub use crosscheck::CrossCheckClock;
pub use dev::DevClock;
#[cfg(target_os = "linux")]
pub use linux::LinuxClock;
#[cfg(feature = "test-util")]
pub use manual::ManualClock;
#[cfg(fuzzing)]
pub use ntp::fuzz_answer;
pub use ntp::{Leap, NtpClock, SyncReport};
#[cfg(fuzzing)]
pub use nts::{fuzz_fields, fuzz_ke_response, fuzz_verify};
pub use refresher::{HELD_POLL, POLL, Refresh, refresher};
pub use servers::{Resolve, Servers};
pub use status::{ClockStatus, FaultCounts, Unchecked};
pub use system::{Mode, SystemClock};
#[cfg(feature = "test-util")]
pub use time::ManualTime;
pub use time::{Moment, OsTime, TimeSource};
pub use wall::Drift;

#[derive(Debug, thiserror::Error)]
pub enum ClockError {
    #[error("no NTP server address")]
    NoServers,
    #[error("NTP: {0}")]
    Io(#[from] io::Error),
    #[error("NTP reply refused: {0}")]
    Reply(&'static str),
    #[error("NTP servers disagree: no point holds a majority")]
    Disagree,
    #[error("{answered} of the NTP servers answered; a sync needs 3")]
    TooFewAnswers { answered: usize },
    #[error("the NTP server sent Kiss-o'-Death {}", String::from_utf8_lossy(.0))]
    Kiss([u8; 4]),
    #[error(transparent)]
    Fault(#[from] ClockFault),
    #[error("{what} panicked: {message}")]
    Panicked { what: &'static str, message: String },
    #[error("NTS: {0}")]
    Nts(#[from] NtsError),
    #[error("chrony can't be reached: {0}")]
    Chrony(#[from] ChronyError),
    #[error("chrony mode reads chrony on Linux only")]
    NotLinux,
}

#[derive(Clone, PartialEq, Debug, thiserror::Error)]
pub enum NtsError {
    #[error("the key exchange response is too long")]
    ResponseTooLong,
    #[error(
        "the key exchange server refused{}",
        .code.map_or_else(String::new, |code| format!(" with error code {code}"))
    )]
    Refused { code: Option<u16> },
    #[error("record type {0} is critical, but isn't known")]
    UnknownCritical(u16),
    #[error("a server name isn't text")]
    ServerName,
    #[error("the server didn't agree NTPv4 with AES-SIV")]
    Disagreed,
    #[error("the server gave no cookies")]
    NoCookies,
    #[error("the server's cookies are too large for a request to carry")]
    CookiesTooLarge,
    #[error("{0:?} isn't a valid host name")]
    HostName(String),
    #[error("a trusted certificate isn't valid: {0}")]
    Certificate(rustls::Error),
    #[error("TLS: {0}")]
    Tls(#[from] rustls::Error),
    #[error("no cookie is left")]
    NoCookieLeft,
    #[error("the request couldn't be sealed")]
    Seal,
    #[error("the system gave no random bytes: {0}")]
    Randomness(getrandom::Error),
    #[error("the server no longer knows our cookies")]
    Nak,
}
