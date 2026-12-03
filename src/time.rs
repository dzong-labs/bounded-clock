use std::sync::Arc;
#[cfg(not(target_os = "linux"))]
use std::{sync::OnceLock, time::Instant};
#[cfg(feature = "test-util")]
use std::{
    sync::atomic::{AtomicU64, Ordering},
    time::Duration,
};

use crate::wall;

const NARROW: u64 = 1_000_000;

const TRIES: usize = 3;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Moment {
    pub wall: u64,
    pub monotonic: u64,
    pub uncertainty: u64,
}

pub trait TimeSource: Send + Sync {
    fn wall(&self) -> u64;

    fn monotonic(&self) -> u64;

    fn moment(&self) -> Moment {
        let mut best = bracket(self);
        for _ in 1..TRIES {
            if best.uncertainty <= NARROW {
                break;
            }
            let next = bracket(self);
            if next.uncertainty < best.uncertainty {
                best = next;
            }
        }
        best
    }
}

fn bracket(time: &(impl TimeSource + ?Sized)) -> Moment {
    let before = time.monotonic();
    let wall = time.wall();
    let after = time.monotonic();
    let uncertainty = after.saturating_sub(before);
    Moment {
        wall,
        monotonic: before + uncertainty / 2,
        uncertainty,
    }
}

impl<T: TimeSource + ?Sized> TimeSource for Arc<T> {
    fn wall(&self) -> u64 {
        (**self).wall()
    }

    fn monotonic(&self) -> u64 {
        (**self).monotonic()
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct OsTime;

impl TimeSource for OsTime {
    fn wall(&self) -> u64 {
        wall::wall_nanos()
    }

    fn monotonic(&self) -> u64 {
        #[cfg(target_os = "linux")]
        return boottime();
        #[cfg(not(target_os = "linux"))]
        return since_start();
    }
}

#[cfg(target_os = "linux")]
#[expect(
    unsafe_code,
    reason = "std has no CLOCK_BOOTTIME, which counts time suspended"
)]
fn boottime() -> u64 {
    // SAFETY: `timespec` holds only integers, so all zeros is a valid value.
    let mut now: libc::timespec = unsafe { std::mem::zeroed() };
    // SAFETY: `now` is a valid `timespec` for `clock_gettime` to write.
    let failed = unsafe { libc::clock_gettime(libc::CLOCK_BOOTTIME, &mut now) };
    assert_eq!(failed, 0, "every supported kernel has CLOCK_BOOTTIME");
    let seconds = u64::try_from(now.tv_sec).unwrap_or(0);
    let nanos = u64::try_from(now.tv_nsec).unwrap_or(0);
    seconds.saturating_mul(1_000_000_000).saturating_add(nanos)
}

#[cfg(not(target_os = "linux"))]
fn since_start() -> u64 {
    static START: OnceLock<Instant> = OnceLock::new();
    let since = START.get_or_init(Instant::now).elapsed();
    u64::try_from(since.as_nanos()).unwrap_or(u64::MAX)
}

#[cfg(feature = "test-util")]
#[derive(Debug, Default)]
pub struct ManualTime {
    wall: AtomicU64,
    monotonic: AtomicU64,
}

#[cfg(feature = "test-util")]
impl ManualTime {
    pub fn new(wall: u64) -> Self {
        Self {
            wall: AtomicU64::new(wall),
            monotonic: AtomicU64::new(0),
        }
    }

    pub fn advance(&self, by: Duration) {
        let by = u64::try_from(by.as_nanos()).unwrap_or(u64::MAX);
        self.wall.fetch_add(by, Ordering::SeqCst);
        self.monotonic.fetch_add(by, Ordering::SeqCst);
    }

    pub fn step(&self, by: i64) {
        self.wall.fetch_add(by.cast_unsigned(), Ordering::SeqCst);
    }
}

#[cfg(feature = "test-util")]
impl TimeSource for ManualTime {
    fn wall(&self) -> u64 {
        self.wall.load(Ordering::SeqCst)
    }

    fn monotonic(&self) -> u64 {
        self.monotonic.load(Ordering::SeqCst)
    }
}

#[cfg(test)]
mod tests {
    use std::{
        thread,
        time::{Duration, Instant, SystemTime, UNIX_EPOCH},
    };

    use parking_lot::Mutex;

    use super::*;

    type TestResult<T = ()> = Result<T, Box<dyn std::error::Error + Send + Sync>>;

    struct Scripted(Mutex<Option<Vec<u64>>>);

    impl Scripted {
        fn new(monotonic: &[u64]) -> Self {
            Self(Mutex::new(Some(monotonic.iter().rev().copied().collect())))
        }

        fn left(&self) -> Option<usize> {
            self.0.lock().as_ref().map(Vec::len)
        }
    }

    impl TimeSource for Scripted {
        fn wall(&self) -> u64 {
            1_000
        }

        fn monotonic(&self) -> u64 {
            let mut script = self.0.lock();
            let next = script.as_mut().and_then(Vec::pop);
            if next.is_none() {
                *script = None;
            }
            next.unwrap_or_default()
        }
    }

    fn moment(monotonic: u64, uncertainty: u64) -> Moment {
        Moment {
            wall: 1_000,
            monotonic,
            uncertainty,
        }
    }

    #[test]
    fn a_narrow_bracket_is_taken_at_once() {
        let time = Scripted::new(&[10, 10 + NARROW, 0, 0]);
        assert_eq!(time.moment(), moment(10 + NARROW / 2, NARROW));
        assert_eq!(time.left(), Some(2));
    }

    #[test]
    fn a_wide_bracket_is_tried_again_and_the_narrowest_kept() {
        let wide = 3 * NARROW;
        let time = Scripted::new(&[0, wide, 100, 100 + 2 * NARROW, 200, 200 + 2 * NARROW]);
        assert_eq!(time.moment(), moment(100 + NARROW, 2 * NARROW));
        assert_eq!(time.left(), Some(0));
        let time = Scripted::new(&[0, wide, 100, 100 + wide, 200, 200 + 4 * NARROW]);
        assert_eq!(time.moment(), moment(wide / 2, wide));
        assert_eq!(time.left(), Some(0));
        let time = Scripted::new(&[0, wide, 100, 100 + NARROW, 7, 7]);
        assert_eq!(time.moment(), moment(100 + NARROW / 2, NARROW));
        assert_eq!(time.left(), Some(2));
    }

    #[test]
    fn a_monotonic_clock_read_out_of_order_has_no_uncertainty() {
        let time = Scripted::new(&[50, 40]);
        assert_eq!(bracket(&time), moment(50, 0));
        assert_eq!(time.left(), Some(0));
    }

    fn nanos(elapsed: Duration) -> TestResult<u64> {
        Ok(u64::try_from(elapsed.as_nanos())?)
    }

    #[test]
    fn the_os_system_clock_reads_between_the_readings_around_it() -> TestResult {
        let since = || nanos(SystemTime::now().duration_since(UNIX_EPOCH)?);
        let before = since()?;
        let wall = OsTime.wall();
        let after = since()?;
        assert!(before <= wall && wall <= after, "{before} {wall} {after}");
        Ok(())
    }

    #[test]
    fn the_os_monotonic_clock_counts_nanoseconds_passing() -> TestResult {
        let outer = Instant::now();
        let first = OsTime.monotonic();
        let inner = Instant::now();
        while inner.elapsed() < Duration::from_millis(1) {
            thread::yield_now();
        }
        let within = inner.elapsed();
        let counted = OsTime.monotonic() - first;
        let around = outer.elapsed();
        assert!(nanos(within)? <= counted, "{within:?} {counted}");
        assert!(counted <= nanos(around)?, "{counted} {around:?}");
        Ok(())
    }

    #[test]
    fn a_shared_source_reads_the_source() {
        let time = Arc::new(ManualTime::new(5));
        time.advance(Duration::from_nanos(3));
        assert_eq!((time.wall(), TimeSource::monotonic(&time)), (8, 3));
    }

    #[test]
    fn manual_time_passes_on_both_clocks_and_steps_on_one() {
        let time = ManualTime::new(1_000);
        assert_eq!((time.wall(), time.monotonic()), (1_000, 0));
        time.advance(Duration::from_nanos(50));
        assert_eq!((time.wall(), time.monotonic()), (1_050, 50));
        time.step(25);
        assert_eq!((time.wall(), time.monotonic()), (1_075, 50));
        time.step(-75);
        assert_eq!((time.wall(), time.monotonic()), (1_000, 50));
    }
}
