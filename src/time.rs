#[cfg(feature = "test-util")]
use std::sync::atomic::{AtomicU64, Ordering};
use std::{
    sync::{
        Arc, OnceLock,
        atomic::{AtomicI64, Ordering::Relaxed},
    },
    time::{Duration, Instant},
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
    /// around it that far apart is.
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

    fn moment(&self) -> Moment {
        (**self).moment()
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
        return kept(raw_with_suspends);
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

fn kept(read: impl FnOnce(&AtomicI64) -> u64) -> u64 {
    static KEPT: AtomicI64 = AtomicI64::new(i64::MIN);
    #[cfg(test)]
    if let Some(scripted) = host::kept() {
        return read(&scripted);
    }
    read(&KEPT)
}

fn raise(kept: &AtomicI64, read: i64) -> i64 {
    raise_from(kept, kept.load(Relaxed), read)
}

fn raise_from(kept: &AtomicI64, seen: i64, read: i64) -> i64 {
    // Writing on every read would contend across threads.
    if read > seen {
        // Another thread may have raised it since it was seen.
        kept.fetch_max(read, Relaxed).max(read)
    } else {
        seen
    }
}

#[cfg(any(test, not(target_os = "linux")))]
fn clamped(kept: &AtomicI64, elapsed: Duration) -> u64 {
    // `Instant` has been seen to step back by microseconds on Windows, which
    // would read as a suspend.
    let nanos = i64::try_from(elapsed.as_nanos()).unwrap_or(i64::MAX);
    raise(kept, nanos).cast_unsigned()
}

#[cfg(target_os = "linux")]
fn raw_with_suspends(kept: &AtomicI64) -> u64 {
    // Boottime before monotonic, so a gap between them only shortens the time
    // suspended: the longest seen is never too long. Raw last, so the value is
    // short of raw's read by no more than the time since the first.
    let boottime = clock(libc::CLOCK_BOOTTIME);
    let monotonic = clock(libc::CLOCK_MONOTONIC);
    let raw = clock(libc::CLOCK_MONOTONIC_RAW);
    // A time namespace's offsets can make it negative.
    let read = boottime
        .cast_signed()
        .saturating_sub(monotonic.cast_signed());
    raw.saturating_add_signed(raise(kept, read))
}

#[cfg(target_os = "linux")]
#[expect(
    unsafe_code,
    reason = "std has neither CLOCK_BOOTTIME nor CLOCK_MONOTONIC_RAW"
)]
fn clock(id: libc::clockid_t) -> u64 {
    // SAFETY: `timespec` holds only integers, so all zeros is a valid value.
    let mut now: libc::timespec = unsafe { std::mem::zeroed() };
    #[cfg(test)]
    let scripted = host::read(host::Source::Clock(id)).map(|read| {
        now.tv_sec = read.as_secs() as _;
        now.tv_nsec = read.subsec_nanos() as _;
    });
    #[cfg(not(test))]
    let scripted = None::<()>;
    if scripted.is_none() {
        // SAFETY: `now` is a valid `timespec` for `clock_gettime` to write.
        let failed = unsafe { libc::clock_gettime(id, &mut now) };
        assert_eq!(failed, 0, "every supported kernel has these clocks");
    }
    let seconds = u64::try_from(now.tv_sec).unwrap_or(0);
    let nanos = u64::try_from(now.tv_nsec).unwrap_or(0);
    seconds.saturating_mul(1_000_000_000).saturating_add(nanos)
}

#[cfg(not(target_os = "linux"))]
fn since_start() -> u64 {
    kept(|highest| clamped(highest, elapsed()))
}

pub(crate) fn elapsed() -> Duration {
    #[cfg(test)]
    if let Some(scripted) = host::read(host::Source::Instant) {
        return scripted;
    }
    static START: OnceLock<Instant> = OnceLock::new();
    START.get_or_init(Instant::now).elapsed()
}

// Stands in for the OS's clocks on the calling thread, so no test reads them.
#[cfg(test)]
pub(crate) mod host {
    use std::{
        cell::RefCell,
        collections::VecDeque,
        sync::{Arc, atomic::AtomicI64},
        time::Duration,
    };

    #[derive(Clone, Copy, PartialEq, Debug)]
    pub(crate) enum Source {
        System,
        #[cfg(target_os = "linux")]
        Clock(libc::clockid_t),
        Instant,
    }

    struct Script {
        left: VecDeque<u64>,
        asked: Vec<Source>,
        kept: Arc<AtomicI64>,
    }

    thread_local! {
        static SCRIPT: RefCell<Option<Script>> = const { RefCell::new(None) };
    }

    pub(crate) fn read(source: Source) -> Option<Duration> {
        SCRIPT.with_borrow_mut(|script| {
            let script = script.as_mut()?;
            script.asked.push(source);
            Some(Duration::from_nanos(
                script.left.pop_front().unwrap_or_default(),
            ))
        })
    }

    pub(super) fn kept() -> Option<Arc<AtomicI64>> {
        SCRIPT.with_borrow(|script| script.as_ref().map(|script| script.kept.clone()))
    }

    pub(crate) fn scripted<T>(reads: &[u64], run: impl FnOnce() -> T) -> (T, Vec<Source>) {
        SCRIPT.set(Some(Script {
            left: reads.iter().copied().collect(),
            asked: Vec::new(),
            kept: Arc::new(AtomicI64::new(i64::MIN)),
        }));
        let ran = run();
        let asked = SCRIPT.take().map(|script| script.asked);
        (ran, asked.unwrap_or_default())
    }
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
    use std::{thread, time::Duration};

    use parking_lot::Mutex;

    use super::{
        host::{Source, scripted},
        *,
    };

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

    #[test]
    fn the_os_system_clock_reads_the_system_clock() {
        let reads = [1_791_417_600_000_000_700, 1_791_417_601_000_009_100];
        let (wall, asked) = scripted(&reads, || [OsTime.wall(), OsTime.wall()]);
        assert_eq!(wall, reads);
        assert_eq!(asked, [Source::System, Source::System]);
    }

    #[test]
    fn the_os_monotonic_clock_counts_nanoseconds_passing() {
        let reads = [3_000_000_005, 4_001_000_012];
        let (monotonic, asked) = scripted(&reads, || [OsTime.monotonic(), OsTime.monotonic()]);
        assert_eq!(monotonic, reads);
        #[cfg(target_os = "linux")]
        assert_eq!(asked, [Source::Clock(libc::CLOCK_BOOTTIME); 2]);
        #[cfg(not(target_os = "linux"))]
        assert_eq!(asked, [Source::Instant; 2]);
    }

    #[test]
    fn a_maximum_kept_across_threads_outlives_an_older_value_brought_late() {
        let kept = AtomicI64::new(i64::MIN);
        // One thread looks, a second raises the maximum, then the first brings
        // what it read before that.
        let seen = kept.load(Ordering::SeqCst);
        assert_eq!(raise(&kept, 200), 200);
        assert_eq!(raise_from(&kept, seen, 150), 200);
        assert_eq!(raise(&kept, 150), 200);
        assert_eq!(raise(&kept, 250), 250);
    }

    #[test]
    fn an_os_clock_never_gives_less_than_it_has_given() {
        let kept = AtomicI64::new(i64::MIN);
        let at = |seconds, nanos| clamped(&kept, Duration::new(seconds, nanos));
        assert_eq!(at(3, 9_100), 3_000_009_100);
        assert_eq!(at(3, 0), 3_000_009_100);
        assert_eq!(at(4, 7), 4_000_000_007);
    }

    #[test]
    fn every_thread_is_given_the_same_maximum() {
        let address = || kept(|kept| std::ptr::from_ref(kept).addr() as u64);
        let here = address();
        assert_eq!(
            thread::scope(|scope| scope.spawn(address).join().ok()),
            Some(here)
        );
    }

    // Boottime, monotonic, then raw, for each read.
    #[cfg(target_os = "linux")]
    #[test]
    fn the_os_unslewed_clock_keeps_the_longest_time_suspended_seen() {
        // Held up between the first two, so the time suspended reads short.
        let held_up = [150, 130, 1_001];
        let reads = [[150, 100, 1_000], held_up, [200, 100, 1_002]].concat();
        let (unslewed, _) = scripted(&reads, || {
            [OsTime.unslewed(), OsTime.unslewed(), OsTime.unslewed()]
        });
        assert_eq!(unslewed, [1_050, 1_051, 1_102]);
    }

    #[cfg(not(target_os = "linux"))]
    #[test]
    fn the_os_unslewed_clock_advances_and_never_goes_backwards() {
        // The third and fourth reads are stepped back by microseconds, as
        // `Instant` can be.
        let (reads, asked) = scripted(&[0, 10_000, 5_000, 4_000, 12_000], || {
            [
                OsTime.unslewed(),
                OsTime.unslewed(),
                OsTime.unslewed(),
                OsTime.monotonic(),
                OsTime.awake(),
            ]
        });
        assert_eq!(reads, [0, 10_000, 10_000, 10_000, 12_000]);
        assert_eq!(asked, [Source::Instant; 5]);
    }

    #[cfg(not(target_os = "linux"))]
    #[test]
    fn an_instant_that_steps_back_is_not_a_suspend() {
        // Awake, monotonic, unslewed, system, monotonic and awake, for each
        // moment.
        let reads = [
            0, 1_000, 2_000, 7, 3_000, 4_000, 20_000, 15_000, 15_000, 7, 15_000, 15_000,
        ];
        let ((first, second), asked) = scripted(&reads, || (OsTime.moment(), OsTime.moment()));
        assert!(!first.suspended_before(second), "{first:?} {second:?}");
        assert_eq!(asked.len(), reads.len());
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn the_os_unslewed_clock_is_the_raw_clock_plus_the_time_suspended() {
        let asked_of = [
            Source::Clock(libc::CLOCK_BOOTTIME),
            Source::Clock(libc::CLOCK_MONOTONIC),
            Source::Clock(libc::CLOCK_MONOTONIC_RAW),
        ];
        let (unslewed, asked) = scripted(&[150, 100, 1_000], || OsTime.unslewed());
        assert_eq!((unslewed, asked.as_slice()), (1_050, &asked_of[..]));
        // A time namespace's offsets can make the time suspended negative.
        let (unslewed, _) = scripted(&[100, 160, 1_000], || OsTime.unslewed());
        assert_eq!(unslewed, 940);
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
        // Awake, boottime, the unslewed clock's three, system, boottime and
        // awake, for each moment, with 500 ns suspended.
        let reads = [
            1_000, 1_510, 1_520, 1_020, 900, 7, 1_530, 1_040, //
            2_001_000, 2_001_510, 2_001_520, 2_001_020, 2_000_900, 7, 2_001_530, 2_001_040,
        ];
        let ((first, second), asked) = scripted(&reads, || (OsTime.moment(), OsTime.moment()));
        assert!(!first.suspended_before(second), "{first:?} {second:?}");
        assert_eq!(suspended(second), (510, 490));
        let boottime = Source::Clock(libc::CLOCK_BOOTTIME);
        let monotonic = Source::Clock(libc::CLOCK_MONOTONIC);
        let moment = [
            monotonic,
            boottime,
            boottime,
            monotonic,
            Source::Clock(libc::CLOCK_MONOTONIC_RAW),
            Source::System,
            boottime,
            monotonic,
        ];
        assert_eq!(asked, [moment, moment].concat());
    }

    // Yields between a moment's two monotonic reads, so that an advance can
    // fall there even on one CPU.
    #[cfg(feature = "test-util")]
    struct Yielding(Arc<ManualTime>);

    #[cfg(feature = "test-util")]
    impl TimeSource for Yielding {
        fn wall(&self) -> u64 {
            self.0.wall()
        }

        fn monotonic(&self) -> u64 {
            TimeSource::monotonic(&self.0)
        }

        fn unslewed(&self) -> u64 {
            thread::yield_now();
            TimeSource::unslewed(&self.0)
        }

        fn awake(&self) -> u64 {
            TimeSource::awake(&self.0)
        }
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
                    // Yielding lets the reader run on one CPU; a burst between
                    // yields keeps reads landing inside an advance.
                    for _ in 0..1_000 {
                        time.advance(Duration::from_nanos(1));
                    }
                    thread::yield_now();
                }
            }
        });
        let time = Yielding(time);
        let first = time.moment();
        let mut told = None;
        let mut overlapped = 0;
        for _ in 0..1_000_000 {
            if overlapped == 100 {
                break;
            }
            let moment = time.moment();
            if first.suspended_before(moment) {
                told = Some(moment);
                break;
            }
            // Its two monotonic reads differ only if an advance fell between.
            overlapped += u32::from(moment.uncertainty > 0);
        }
        done.store(true, Ordering::Relaxed);
        assert!(advancing.join().is_ok());
        assert_eq!(told, None);
        assert_eq!(overlapped, 100);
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

    struct OwnMoment(Moment);

    impl TimeSource for OwnMoment {
        fn wall(&self) -> u64 {
            0
        }

        fn monotonic(&self) -> u64 {
            0
        }

        fn unslewed(&self) -> u64 {
            0
        }

        fn awake(&self) -> u64 {
            0
        }

        fn moment(&self) -> Moment {
            self.0
        }
    }

    #[test]
    fn a_shared_source_takes_the_sources_own_moment() {
        let own = Moment {
            wall: 1,
            monotonic: 2,
            unslewed: 3,
            uncertainty: 4,
            suspended_at_most: 6,
            suspended_at_least: 5,
        };
        let time = Arc::new(OwnMoment(own));
        assert_eq!(TimeSource::moment(&time), own);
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
