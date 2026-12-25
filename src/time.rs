use std::sync::Arc;
#[cfg(target_os = "linux")]
use std::sync::atomic::{AtomicI64, Ordering::Relaxed};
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
    pub unslewed: u64,
    pub uncertainty: u64,
    /// No less than the time suspended, `monotonic` less `awake`, at any
    /// instant before the system clock was read.
    pub suspended_at_most: i64,
    /// No more than the time suspended at any instant after the system clock
    /// was read.
    pub suspended_at_least: i64,
}

impl Moment {
    #[cfg_attr(not(target_os = "linux"), allow(dead_code))]
    pub(crate) fn latest(self) -> u64 {
        self.monotonic.saturating_add(self.uncertainty.div_ceil(2))
    }

    // Holds only if a suspend, or a restored process, has changed the time
    // suspended between the two, however long the reads were held apart.
    pub(crate) fn suspended_before(self, later: Self) -> bool {
        later.suspended_at_least > self.suspended_at_most
            || later.suspended_at_most < self.suspended_at_least
    }

    pub(crate) fn width(self) -> u64 {
        let apart = self
            .suspended_at_most
            .saturating_sub(self.suspended_at_least);
        self.uncertainty.max(u64::try_from(apart).unwrap_or(0))
    }
}

pub trait TimeSource: Send + Sync {
    fn wall(&self) -> u64;

    /// Counts time suspended and never steps. Slewed as the system clock is,
    /// where the platform can, so only steps and pauses show between the two.
    /// On Linux it must be: `LinuxClock` compares the two over its whole life,
    /// and carries as a step whatever one gains on the other.
    fn monotonic(&self) -> u64;

    /// Counts time suspended, at a rate no time service adjusts, within
    /// 500 ppm of actual time. Never decreases. A value composed from several
    /// reads may fall short of the clock at its last read by no more than the
    /// time since its first, and exceeds it only across a suspend.
    fn unslewed(&self) -> u64;

    /// Counts what `monotonic` counts but the time suspended, slewed as it is,
    /// and never steps: `CLOCK_MONOTONIC` on Linux, where `monotonic` is
    /// `CLOCK_BOOTTIME`. A suspend must add to `monotonic` less this whatever
    /// it adds to the system clock. A platform with no such pair returns what
    /// `monotonic` does, and a suspend then shows only as a jump.
    fn awake(&self) -> u64;

    /// The system clock's read must be within half of `uncertainty`, rounded
    /// up, of `monotonic`, as the middle of two reads of the monotonic clock
    /// around it that far apart is: `LinuxClock` carries a step by that.
    fn moment(&self) -> Moment {
        let mut best = bracket(self);
        for _ in 1..TRIES {
            if best.width() <= NARROW {
                break;
            }
            let next = bracket(self);
            if next.width() < best.width() {
                best = next;
            }
        }
        best
    }
}

fn bracket(time: &(impl TimeSource + ?Sized)) -> Moment {
    // `awake` outside `monotonic` on each side, so the two bounds on the time
    // suspended hold however the reads are spaced.
    let awake_before = time.awake();
    let before = time.monotonic();
    let unslewed = time.unslewed();
    let wall = time.wall();
    let after = time.monotonic();
    let awake_after = time.awake();
    let suspended =
        |monotonic: u64, awake: u64| wall::clamp_i64(i128::from(monotonic) - i128::from(awake));
    let uncertainty = after.saturating_sub(before);
    Moment {
        wall,
        monotonic: before + uncertainty / 2,
        unslewed,
        uncertainty,
        suspended_at_most: suspended(before, awake_before),
        suspended_at_least: suspended(after, awake_after),
    }
}

impl<T: TimeSource + ?Sized> TimeSource for Arc<T> {
    fn wall(&self) -> u64 {
        (**self).wall()
    }

    fn monotonic(&self) -> u64 {
        (**self).monotonic()
    }

    fn unslewed(&self) -> u64 {
        (**self).unslewed()
    }

    fn awake(&self) -> u64 {
        (**self).awake()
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
        return clock(libc::CLOCK_BOOTTIME);
        #[cfg(not(target_os = "linux"))]
        return since_start();
    }

    fn unslewed(&self) -> u64 {
        #[cfg(target_os = "linux")]
        return raw_with_suspends();
        #[cfg(not(target_os = "linux"))]
        return since_start();
    }

    fn awake(&self) -> u64 {
        #[cfg(target_os = "linux")]
        return clock(libc::CLOCK_MONOTONIC);
        #[cfg(not(target_os = "linux"))]
        return since_start();
    }
}

#[cfg(target_os = "linux")]
fn raw_with_suspends() -> u64 {
    // Boottime before monotonic, so a gap between them only shortens the time
    // suspended: the longest seen is never too long. Raw last, so the value is
    // short of raw's read by no more than the time since the first.
    static SUSPENDED: AtomicI64 = AtomicI64::new(i64::MIN);
    let boottime = clock(libc::CLOCK_BOOTTIME);
    let monotonic = clock(libc::CLOCK_MONOTONIC);
    let raw = clock(libc::CLOCK_MONOTONIC_RAW);
    // A time namespace's offsets can make it negative.
    let read = boottime
        .cast_signed()
        .saturating_sub(monotonic.cast_signed());
    let mut suspended = SUSPENDED.load(Relaxed);
    // Writing on every read would contend across threads.
    if read > suspended {
        suspended = SUSPENDED.fetch_max(read, Relaxed).max(read);
    }
    raw.saturating_add_signed(suspended)
}

#[cfg(target_os = "linux")]
#[expect(
    unsafe_code,
    reason = "std has neither CLOCK_BOOTTIME nor CLOCK_MONOTONIC_RAW"
)]
fn clock(id: libc::clockid_t) -> u64 {
    // SAFETY: `timespec` holds only integers, so all zeros is a valid value.
    let mut now: libc::timespec = unsafe { std::mem::zeroed() };
    // SAFETY: `now` is a valid `timespec` for `clock_gettime` to write.
    let failed = unsafe { libc::clock_gettime(id, &mut now) };
    assert_eq!(failed, 0, "every supported kernel has these clocks");
    let seconds = u64::try_from(now.tv_sec).unwrap_or(0);
    let nanos = u64::try_from(now.tv_nsec).unwrap_or(0);
    seconds.saturating_mul(1_000_000_000).saturating_add(nanos)
}

#[cfg(not(target_os = "linux"))]
fn since_start() -> u64 {
    static START: OnceLock<Instant> = OnceLock::new();
    let since = START.get_or_init(Instant::now).elapsed();
    wall::saturate(since.as_nanos())
}

#[cfg(feature = "test-util")]
#[derive(Debug, Default)]
pub struct ManualTime {
    wall: AtomicU64,
    unslewed: AtomicU64,
    awake: AtomicU64,
    // Kept apart from `awake`, so no read sees one clock moved and not the
    // other, which would tell a suspend that didn't happen.
    suspended: AtomicU64,
}

#[cfg(feature = "test-util")]
impl ManualTime {
    pub fn new(wall: u64) -> Self {
        Self {
            wall: AtomicU64::new(wall),
            unslewed: AtomicU64::new(0),
            awake: AtomicU64::new(0),
            suspended: AtomicU64::new(0),
        }
    }

    pub fn advance(&self, by: Duration) {
        self.advance_slewed(by, by);
    }

    /// The unslewed clock counts `unslewed` while the system and monotonic
    /// clocks, slewed, count `counted`.
    pub fn advance_slewed(&self, unslewed: Duration, counted: Duration) {
        let nanos = |by: Duration| wall::saturate(by.as_nanos());
        self.wall.fetch_add(nanos(counted), Ordering::SeqCst);
        self.unslewed.fetch_add(nanos(unslewed), Ordering::SeqCst);
        self.awake.fetch_add(nanos(counted), Ordering::SeqCst);
    }

    /// A suspend the kernel counts as `counted`, however long it lasted: the
    /// system, monotonic and unslewed clocks gain that, and `awake` nothing.
    pub fn suspend(&self, counted: Duration) {
        let counted = wall::saturate(counted.as_nanos());
        self.wall.fetch_add(counted, Ordering::SeqCst);
        self.suspended.fetch_add(counted, Ordering::SeqCst);
        self.unslewed.fetch_add(counted, Ordering::SeqCst);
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
        self.awake()
            .wrapping_add(self.suspended.load(Ordering::SeqCst))
    }

    fn unslewed(&self) -> u64 {
        self.unslewed.load(Ordering::SeqCst)
    }

    fn awake(&self) -> u64 {
        self.awake.load(Ordering::SeqCst)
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
        fn awake(&self) -> u64 {
            0
        }

        fn wall(&self) -> u64 {
            1_000
        }

        fn unslewed(&self) -> u64 {
            0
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

    fn bracketed(moment: Moment) -> (u64, u64) {
        (moment.monotonic, moment.uncertainty)
    }

    #[test]
    fn a_narrow_bracket_is_taken_at_once() {
        let time = Scripted::new(&[10, 10 + NARROW, 0, 0]);
        assert_eq!(bracketed(time.moment()), (10 + NARROW / 2, NARROW));
        assert_eq!(time.left(), Some(2));
    }

    #[test]
    fn a_wide_bracket_is_tried_again_and_the_narrowest_kept() {
        let wide = 3 * NARROW;
        let time = Scripted::new(&[0, wide, 100, 100 + 2 * NARROW, 200, 200 + 2 * NARROW]);
        assert_eq!(bracketed(time.moment()), (100 + NARROW, 2 * NARROW));
        assert_eq!(time.left(), Some(0));
        let time = Scripted::new(&[0, wide, 100, 100 + wide, 200, 200 + 4 * NARROW]);
        assert_eq!(bracketed(time.moment()), (wide / 2, wide));
        assert_eq!(time.left(), Some(0));
        let time = Scripted::new(&[0, wide, 100, 100 + NARROW, 7, 7]);
        assert_eq!(bracketed(time.moment()), (100 + NARROW / 2, NARROW));
        assert_eq!(time.left(), Some(2));
    }

    #[test]
    fn a_monotonic_clock_read_out_of_order_has_no_uncertainty() {
        let time = Scripted::new(&[50, 40]);
        assert_eq!(bracketed(bracket(&time)), (50, 0));
        assert_eq!(time.left(), Some(0));
    }

    struct Counting(AtomicU64);

    impl TimeSource for Counting {
        fn awake(&self) -> u64 {
            0
        }

        fn wall(&self) -> u64 {
            self.0.load(Ordering::SeqCst)
        }

        fn monotonic(&self) -> u64 {
            0
        }

        fn unslewed(&self) -> u64 {
            self.0.fetch_add(10, Ordering::SeqCst)
        }
    }

    #[test]
    fn a_moment_reads_the_unslewed_clock_before_the_system_clock() {
        let moment = bracket(&Counting(AtomicU64::new(100)));
        assert_eq!((moment.unslewed, moment.wall), (100, 110));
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
    fn the_os_unslewed_clock_advances_and_never_goes_backwards() -> TestResult {
        let reads: Vec<_> = thread::scope(|scope| {
            let read = || {
                let mut last = OsTime.unslewed();
                let first = last;
                let started = Instant::now();
                let mut backwards = 0;
                while started.elapsed() < Duration::from_millis(50) {
                    let next = OsTime.unslewed();
                    backwards += u32::from(next < last);
                    last = next;
                }
                (first, last, backwards)
            };
            let threads: Vec<_> = (0..4).map(|_| scope.spawn(read)).collect();
            threads.into_iter().map(|thread| thread.join()).collect()
        });
        for read in reads {
            let (first, last, backwards) = read.map_err(|_| "a reader panicked")?;
            assert_eq!(backwards, 0);
            // Half the time waited, so a slew of the host's `Instant` can't fail it.
            assert!(
                last - first >= nanos(Duration::from_millis(25))?,
                "{first} {last}"
            );
        }
        Ok(())
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn the_os_unslewed_clock_is_the_raw_clock_plus_the_time_suspended() {
        let expected = || {
            let suspended = clock(libc::CLOCK_BOOTTIME).cast_signed()
                - clock(libc::CLOCK_MONOTONIC).cast_signed();
            clock(libc::CLOCK_MONOTONIC_RAW).saturating_add_signed(suspended)
        };
        let before = expected();
        let unslewed = OsTime.unslewed();
        let after = expected();
        let ms = 1_000_000;
        assert!(
            before <= unslewed + ms && unslewed <= after + ms,
            "{before} {unslewed} {after}"
        );
    }

    struct Reads(Mutex<Vec<u64>>);

    impl Reads {
        fn new(reads: &[u64]) -> Self {
            Self(Mutex::new(reads.iter().rev().copied().collect()))
        }

        fn next(&self) -> u64 {
            self.0.lock().pop().unwrap_or_default()
        }
    }

    impl TimeSource for Reads {
        fn wall(&self) -> u64 {
            0
        }

        fn monotonic(&self) -> u64 {
            self.next()
        }

        fn unslewed(&self) -> u64 {
            0
        }

        fn awake(&self) -> u64 {
            self.next()
        }
    }

    fn suspended(moment: Moment) -> (i64, i64) {
        (moment.suspended_at_most, moment.suspended_at_least)
    }

    #[test]
    fn a_moment_bounds_the_time_suspended_from_outside_its_reads() {
        let moment = bracket(&Reads::new(&[10, 110, 130, 45]));
        assert_eq!(suspended(moment), (100, 85));
        // A time namespace's offsets can make it negative.
        let moment = bracket(&Reads::new(&[100, 40, 40, 100]));
        assert_eq!(suspended(moment), (-60, -60));
    }

    #[test]
    fn a_moment_held_up_around_the_time_suspended_is_tried_again() {
        let late = 3 * NARROW;
        let time = Reads::new(&[0, late, late, late, 0, 100, 100, 100]);
        assert_eq!(suspended(time.moment()), (100, 0));
        assert_eq!(time.0.lock().len(), 0);
        let time = Reads::new(&[0, NARROW, NARROW, NARROW, 7]);
        assert_eq!(suspended(time.moment()), (NARROW.cast_signed(), 0));
        assert_eq!(time.0.lock().len(), 1);
    }

    fn told(earlier: (i64, i64), later: (i64, i64)) -> bool {
        let at = |(suspended_at_most, suspended_at_least)| Moment {
            wall: 0,
            monotonic: 0,
            unslewed: 0,
            uncertainty: 0,
            suspended_at_most,
            suspended_at_least,
        };
        at(earlier).suspended_before(at(later))
    }

    #[test]
    fn a_change_in_the_time_suspended_is_told_only_past_both_bounds() {
        let earlier = (20, 10);
        assert!(!told(earlier, (30, 20)));
        assert!(told(earlier, (30, 21)));
        assert!(!told(earlier, (10, 0)));
        assert!(told(earlier, (9, 0)));
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn the_os_clocks_time_suspended_holds_still() {
        let first = OsTime.moment();
        let before = OsTime.awake();
        thread::sleep(Duration::from_millis(1));
        assert!(OsTime.awake() >= before + 1_000_000);
        let second = OsTime.moment();
        assert!(!first.suspended_before(second), "{first:?} {second:?}");
        let apart = second.suspended_at_most - second.suspended_at_least;
        assert!((0..1_000_000_000).contains(&apart), "{second:?}");
        let expected =
            clock(libc::CLOCK_BOOTTIME).cast_signed() - clock(libc::CLOCK_MONOTONIC).cast_signed();
        let second = second.suspended_at_most;
        assert!(
            expected.abs_diff(second) < 1_000_000_000,
            "{expected} {second}"
        );
    }

    #[cfg(feature = "test-util")]
    #[test]
    fn manual_time_advanced_beside_a_moment_tells_no_suspend() {
        use std::sync::atomic::AtomicBool;
        let time = Arc::new(ManualTime::new(1_000));
        let done = Arc::new(AtomicBool::new(false));
        let advancing = thread::spawn({
            let (time, done) = (time.clone(), done.clone());
            move || {
                while !done.load(Ordering::Relaxed) {
                    time.advance(Duration::from_nanos(1));
                }
            }
        });
        let first = time.moment();
        let told = (0..100_000)
            .map(|_| time.moment())
            .find(|&moment| first.suspended_before(moment));
        done.store(true, Ordering::Relaxed);
        assert!(advancing.join().is_ok());
        assert_eq!(told, None);
    }

    #[test]
    fn manual_time_counts_a_suspend_on_all_but_the_awake_clock() {
        let time = Arc::new(ManualTime::new(1_000));
        time.advance_slewed(Duration::from_nanos(12), Duration::from_nanos(11));
        time.suspend(Duration::from_nanos(100));
        assert_eq!(
            (time.wall(), time.monotonic(), time.unslewed()),
            (1_111, 111, 112)
        );
        assert_eq!(TimeSource::awake(&time), 11);
    }

    #[test]
    fn a_shared_source_reads_the_source() {
        let time = Arc::new(ManualTime::new(5));
        time.advance(Duration::from_nanos(3));
        assert_eq!((time.wall(), TimeSource::monotonic(&time)), (8, 3));
        assert_eq!(TimeSource::unslewed(&time), 3);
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
        assert_eq!(time.unslewed(), 50);
        time.advance_slewed(Duration::from_nanos(12), Duration::from_nanos(11));
        assert_eq!(
            (time.wall(), time.monotonic(), time.unslewed()),
            (1_011, 61, 62)
        );
    }
}
