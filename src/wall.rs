//! The system clock, and the samples that bound it.
//!
//! A sample measures how far the system clock is from true time. From then
//! on, true time is read off the monotonic clock, which a step of the
//! system clock doesn't move, and the bound grows by the drift allowance.
//! Comparing the two clocks catches a step: a small one widens the bound
//! by its size, and a large one is a jump that faults the clock until a
//! fresh sample.

use std::{
    collections::VecDeque,
    time::{Duration, SystemTime, UNIX_EPOCH},
};

use parking_lot::Mutex;

use crate::{Clock, ClockFault, Nanos, Reading};

use crate::{Moment, TimeSource};

/// The most a disciplined clock is assumed to drift, in parts per million:
/// the rate the Linux kernel grows its own error bound by.
const MAX_DRIFT_PPM: u128 = 500;

/// The fastest chrony slews the system clock to correct it, in parts per
/// million: its maxslewrate default, 83,333 ppm.
#[cfg_attr(not(target_os = "linux"), allow(dead_code))]
pub(crate) const MAX_SLEW_PPM: u128 = 83_333;

/// How far chrony can have slewed the clock in `elapsed` nanoseconds.
#[cfg_attr(not(target_os = "linux"), allow(dead_code))]
pub(crate) fn slewed(elapsed: u64) -> u64 {
    saturate(u128::from(elapsed) * MAX_SLEW_PPM / 1_000_000)
}

/// A clock whose bound is wider than this is unsynchronized: a wait would
/// take seconds.
pub(crate) const MAX_BOUND: u64 = 1_000_000_000;

/// The most the system clock may move against the monotonic clock before
/// it counts as a jump, 10 ms.
const MAX_STEP: u64 = 10_000_000;

/// How many samples a clock keeps, as NTP's clock filter does.
const WINDOW: usize = 8;

/// Nanoseconds since the Unix epoch, by the system clock.
pub(crate) fn wall_nanos() -> u64 {
    since_epoch(SystemTime::now())
}

/// Nanoseconds from the Unix epoch to `time`, or 0 for a time before it.
fn since_epoch(time: SystemTime) -> u64 {
    time.duration_since(UNIX_EPOCH)
        .map_or(0, |since| saturate(since.as_nanos()))
}

fn saturate(nanos: u128) -> u64 {
    u64::try_from(nanos).unwrap_or(u64::MAX)
}

/// How far a clock may have drifted in `elapsed`, in nanoseconds.
pub(crate) fn drift(elapsed: Duration) -> u64 {
    saturate(elapsed.as_nanos() * MAX_DRIFT_PPM / 1_000_000)
}

/// The drift allowed until the window measures the monotonic clock's rate,
/// in parts per billion: 500 ppm.
pub(crate) const MAX_DRIFT_PPB: u64 = 500_000;

/// A measured rate's margin, half again, for a rate that creeps.
const MARGIN_PERCENT: u64 = 50;

/// A measured rate's floor, 20 ppm, for the wander a quiet clock still has
/// as its temperature changes.
const FLOOR_PPB: u64 = 20_000;

/// How far a clock drifting at `ppb` parts per billion may have drifted in
/// `elapsed`, in nanoseconds, rounded up.
pub(crate) fn drift_at(elapsed: Duration, ppb: u64) -> u64 {
    saturate((elapsed.as_nanos() * u128::from(ppb)).div_ceil(1_000_000_000))
}

/// The monotonic clock's rate against true time, as the window measures it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Drift {
    /// The range the rate must lie in, in parts per billion, while the
    /// rate holds steady; `None` when the window can't measure it.
    pub measured: Option<(i64, i64)>,
    /// The rate a sample's bound grows by, in parts per billion: the
    /// measured rate's edge farthest from zero, half again, plus 20 ppm,
    /// and never more than 500 ppm, which it falls back to.
    pub allowance: u64,
    /// The monotonic time the measurement spans, in nanoseconds, from the
    /// window's oldest sample to its newest: 0 when unmeasured. The rate is
    /// evidence only over that long, so a sample older than it grows at
    /// 500 ppm for the rest.
    pub baseline: u64,
}

impl Drift {
    /// Nothing measured: 500 ppm from the start.
    pub(crate) const UNMEASURED: Self = Self {
        measured: None,
        allowance: MAX_DRIFT_PPB,
        baseline: 0,
    };

    /// How far a sample `elapsed` old may have drifted: at the allowance
    /// for as long as the measurement spans, and at 500 ppm after that.
    pub(crate) fn grown(&self, elapsed: Duration) -> u64 {
        let baseline = Duration::from_nanos(self.baseline);
        let measured = drift_at(elapsed.min(baseline), self.allowance);
        let beyond = drift_at(elapsed.saturating_sub(baseline), MAX_DRIFT_PPB);
        measured.saturating_add(beyond)
    }

    /// The drift of a window of `samples`, in the order they were taken.
    fn of<'a>(samples: impl Iterator<Item = &'a Taken> + Clone) -> Self {
        let Some(measured) = measure(samples.clone()) else {
            return Self::UNMEASURED;
        };
        let measured = Some(measured);
        let span = |taken: Option<&Taken>| taken.map_or(0, |taken| taken.at.monotonic);
        let baseline = span(samples.clone().last()).saturating_sub(span(samples.clone().next()));
        let allowance = measured.map_or(MAX_DRIFT_PPB, |(low, high)| {
            let worst = low.unsigned_abs().max(high.unsigned_abs());
            let worst = u64::try_from(worst).unwrap_or(u64::MAX);
            let margined = worst.saturating_mul(100 + MARGIN_PERCENT) / 100;
            margined.saturating_add(FLOOR_PPB).min(MAX_DRIFT_PPB)
        });
        Self {
            measured: measured.map(|(low, high)| (clamp_i64(low), clamp_i64(high))),
            allowance,
            baseline,
        }
    }
}

pub(crate) fn clamp_i64(value: i128) -> i64 {
    value.clamp(i64::MIN.into(), i64::MAX.into()) as i64
}

/// The range the monotonic clock's rate against true time must lie in, in
/// parts per billion: every pair of samples bounds it, from how far true
/// time minus monotonic time moved between them, give or take their bounds
/// and their moments' uncertainty. `None` with fewer than two samples, or
/// when the pairs don't agree, as when the rate changed.
fn measure<'a>(samples: impl Iterator<Item = &'a Taken> + Clone) -> Option<(i128, i128)> {
    let offset = |taken: &Taken| {
        i128::from(taken.at.wall) + i128::from(taken.sample.offset) - i128::from(taken.at.monotonic)
    };
    let mut pairs = Vec::new();
    for (at, later) in samples.clone().enumerate() {
        for earlier in samples.clone().take(at) {
            let span = i128::from(later.at.monotonic) - i128::from(earlier.at.monotonic);
            if span <= 0 {
                continue;
            }
            let moved = offset(later) - offset(earlier);
            let slop = i128::from(earlier.sample.bound)
                + i128::from(later.sample.bound)
                + i128::from(earlier.at.uncertainty)
                + i128::from(later.at.uncertainty);
            let billions = |nanos: i128| nanos * 1_000_000_000;
            let low = billions(moved - slop).div_euclid(span);
            let high = -billions(-(moved + slop)).div_euclid(span);
            pairs.push((low, high));
        }
    }
    meet(pairs)
}

/// The reading `bound` nanoseconds either side of `at`, or
/// [`ClockFault::Unsynchronized`] when the bound is past [`MAX_BOUND`].
pub(crate) fn reading(at: u64, bound: u64) -> Result<Reading, ClockFault> {
    if bound > MAX_BOUND {
        return Err(ClockFault::Unsynchronized);
    }
    Ok(Reading {
        earliest: Nanos(at.saturating_sub(bound)),
        latest: Nanos(at.saturating_add(bound)),
    })
}

/// How much `step`, how far the system clock moved against the monotonic
/// clock, widens a bound: its size plus `slack`, the uncertainty of the
/// moments it was measured between. [`ClockFault::Jumped`] when it is past
/// [`MAX_STEP`] by more than the slack and `excused`, the most the two
/// clocks may run apart without a step, as when a time service slews the
/// system clock but not the monotonic one.
pub(crate) fn step(step: i128, slack: u64, excused: u64) -> Result<u64, ClockFault> {
    let size = step.unsigned_abs();
    if size > u128::from(MAX_STEP) + u128::from(slack) + u128::from(excused) {
        return Err(ClockFault::Jumped {
            by: clamp_i64(step),
        });
    }
    Ok(saturate(size).saturating_add(slack))
}

/// Nanoseconds of `elapsed`, signed.
pub(crate) fn nanos(elapsed: Duration) -> i128 {
    i128::from(saturate(elapsed.as_nanos()))
}

/// How long until a clock whose earliest time is `earliest`, at or before
/// `until`, passes it.
pub(crate) fn until_past(earliest: Nanos, until: Nanos) -> Duration {
    Duration::from_nanos(until.0.saturating_sub(earliest.0).saturating_add(1))
}

/// Sleeps until `clock`'s earliest time is past `until`. A bound
/// that grows during a sleep takes another, and a fault ends the wait.
pub(crate) async fn wait(clock: &(impl Clock + Sync), until: Nanos) -> Result<(), ClockFault> {
    loop {
        let earliest = clock.now()?.earliest;
        if earliest > until {
            return Ok(());
        }
        tokio::time::sleep(until_past(earliest, until)).await;
    }
}

/// Steps of the system clock the kernel's bound doesn't cover yet.
///
/// chrony rewrites the kernel's bound on every update, so the bound
/// dropping shows an update, not that the update saw the step: the first
/// drop after a step may come from a measurement taken before it. The
/// second can't, since its measurement followed the first update. So the
/// carry holds until the second drop, then decays at the fastest chrony
/// slews, [`MAX_SLEW_PPM`]. After a large step that can keep the
/// clock `Unsynchronized` for up to two chrony polls, 1024 s each at its
/// longest: the price of never claiming a bound that misses true time.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[cfg_attr(not(target_os = "linux"), allow(dead_code))]
pub(crate) struct Carry {
    steps: u64,
    /// Drops of the kernel's bound since the last step.
    drops: u8,
    /// The monotonic time of the second drop, when the decay began.
    decaying_since: Option<u64>,
}

#[cfg_attr(not(target_os = "linux"), allow(dead_code))]
impl Carry {
    /// The steps still uncovered at monotonic time `now`.
    pub(crate) fn at(self, now: u64) -> u64 {
        match self.decaying_since {
            Some(since) => self.steps.saturating_sub(slewed(now.saturating_sub(since))),
            None => self.steps,
        }
    }

    /// The carry after a reading at monotonic time `now` that saw a step
    /// of `size`, or none at 0, and the kernel's bound drop or not. A new
    /// step adds to what's left and starts the count of drops again.
    pub(crate) fn next(self, size: u64, dropped: bool, now: u64) -> Self {
        if size > 0 {
            return Self {
                steps: self.at(now).saturating_add(size),
                ..Self::default()
            };
        }
        if !dropped || self.steps == 0 || self.decaying_since.is_some() {
            return self;
        }
        let drops = self.drops.saturating_add(1);
        Self {
            drops,
            decaying_since: (drops >= 2).then_some(now),
            ..self
        }
    }
}

/// The step a reading saw: the clocks' divergence, beyond `slack`, the
/// uncertainty of the moments it was measured between, or a jump's size.
/// A divergence within the slack is noise, and carrying it would grow the
/// bound with every reading.
#[cfg_attr(not(target_os = "linux"), allow(dead_code))]
pub(crate) fn stepped(step: Result<u64, ClockFault>, slack: u64) -> u64 {
    match step {
        Ok(widen) => {
            let divergence = widen.saturating_sub(slack);
            if divergence > slack { divergence } else { 0 }
        }
        Err(ClockFault::Jumped { by }) => by.unsigned_abs(),
        Err(_) => 0,
    }
}

/// The system clock's error when sampled: true time is the system clock
/// plus `offset` nanoseconds, give or take `bound`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Sample {
    pub(crate) offset: i64,
    pub(crate) bound: u64,
}

/// A sample, with the moment it is measured against.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Taken {
    pub(crate) sample: Sample,
    pub(crate) at: Moment,
}

impl Taken {
    /// True time as this sample bounds it, its low and high ends, at
    /// moment `now`, its bound growing as `drifting` allows.
    fn range(&self, now: Moment, drifting: Drift) -> Result<(i128, i128), ClockFault> {
        let elapsed = Duration::from_nanos(now.monotonic.saturating_sub(self.at.monotonic));
        let elapsed_nanos = nanos(elapsed);
        let moved = i128::from(now.wall) - i128::from(self.at.wall);
        let slack = self.at.uncertainty.saturating_add(now.uncertainty);
        // Off Linux the monotonic clock isn't slewed with the system clock,
        // so the two may run apart by the drift allowance either way.
        let excused = drift(elapsed).saturating_mul(2);
        let widen = step(moved - elapsed_nanos, slack, excused)?;
        let center = i128::from(self.at.wall) + i128::from(self.sample.offset) + elapsed_nanos;
        let drifted = drifting.grown(elapsed);
        let bound = i128::from(self.sample.bound) + i128::from(drifted) + i128::from(widen);
        Ok((center - bound, center + bound))
    }
}

/// Where every range meets, or `None` when there are none or two don't
/// overlap.
pub(crate) fn meet(ranges: impl IntoIterator<Item = (i128, i128)>) -> Option<(i128, i128)> {
    let (low, high) = ranges
        .into_iter()
        .reduce(|(low, high), (l, h)| (low.max(l), high.min(h)))?;
    (low <= high).then_some((low, high))
}

/// The reading spanning `low` to `high`.
fn spanning(low: i128, high: i128) -> Result<Reading, ClockFault> {
    if (high - low) / 2 > i128::from(MAX_BOUND) {
        return Err(ClockFault::Unsynchronized);
    }
    let clamp = |at: i128| u64::try_from(at.max(0)).unwrap_or(u64::MAX);
    Ok(Reading {
        earliest: Nanos(clamp(low)),
        latest: Nanos(clamp(high)),
    })
}

/// The last few samples, read against a time source. A reading is where
/// all of them meet, so one sample with a slow round trip doesn't widen
/// the bound.
#[derive(Debug)]
pub(crate) struct Sampled<T> {
    time: T,
    window: Mutex<Window>,
}

/// The samples, the drift they measure, and when a leap second the newest
/// announces falls. The newest is kept apart, so a window always holds one.
#[derive(Debug)]
struct Window {
    /// Oldest first.
    older: VecDeque<Taken>,
    newest: Taken,
    drift: Drift,
    leap: Option<Nanos>,
}

impl Window {
    fn of(older: VecDeque<Taken>, newest: Taken, leap: Option<Nanos>) -> Self {
        let drift = Drift::of(older.iter().chain([&newest]));
        Self {
            older,
            newest,
            drift,
            leap,
        }
    }

    /// Every sample, oldest first.
    fn samples(&self) -> impl Iterator<Item = &Taken> {
        self.older.iter().chain([&self.newest])
    }
}

impl<T: TimeSource> Sampled<T> {
    #[cfg(test)]
    pub(crate) fn new(sample: Sample, time: T) -> Self {
        let at = time.moment();
        Self::taking(Taken { sample, at }, None, time)
    }

    /// A window of one sample, which announces a leap second at `leap`.
    pub(crate) fn taking(first: Taken, leap: Option<Nanos>, time: T) -> Self {
        Self {
            time,
            window: Mutex::new(Window::of(VecDeque::new(), first, leap)),
        }
    }

    /// The drift the window measures.
    pub(crate) fn drift(&self) -> Drift {
        self.window.lock().drift
    }

    /// Monotonic time since the newest sample was taken.
    pub(crate) fn since_newest(&self) -> Duration {
        let newest = self.window.lock().newest;
        Duration::from_nanos(self.time.monotonic().saturating_sub(newest.at.monotonic))
    }

    pub(crate) fn time(&self) -> &T {
        &self.time
    }

    #[cfg(test)]
    pub(crate) fn add(&self, sample: Sample) -> Result<(), ClockFault> {
        let at = self.time.moment();
        self.take(Taken { sample, at }, None)
    }

    /// Adds a fresh sample, which announces a leap second at `leap`. A leap
    /// announced before is kept until a sample taken after it, so servers
    /// that drop the flag early don't clear it. Samples from before a jump
    /// leave the window. [`ClockFault::Drifted`]
    /// when the sample doesn't overlap the rest, which then leave the
    /// window too, so the clock reads from the fresh sample alone.
    pub(crate) fn take(&self, fresh: Taken, leap: Option<Nanos>) -> Result<(), ClockFault> {
        let mut window = self.window.lock();
        let true_time = Nanos(fresh.at.wall.saturating_add_signed(fresh.sample.offset));
        let leap = leap.or(window.leap.filter(|&leap| true_time < leap));
        let drift = window.drift;
        let ranges: Vec<_> = window
            .samples()
            .map(|taken| taken.range(fresh.at, drift))
            .collect();
        let mut samples: VecDeque<_> = window
            .samples()
            .zip(&ranges)
            .filter(|(_, range)| range.is_ok())
            .map(|(taken, _)| *taken)
            .collect();
        let earlier = ranges.into_iter().filter_map(Result::ok);
        let ours = fresh.range(fresh.at, drift)?;
        let agrees = samples.is_empty() || meet(earlier.chain([ours])).is_some();
        if !agrees {
            samples.clear();
        }
        if samples.len() == WINDOW {
            samples.pop_front();
        }
        *window = Window::of(samples, fresh, leap);
        if agrees {
            Ok(())
        } else {
            Err(ClockFault::Drifted)
        }
    }

    /// Where the window's samples meet. [`ClockFault::Jumped`] when the
    /// system clock jumped since the newest sample, and
    /// [`ClockFault::Unsynchronized`] once true time may be past a leap
    /// second the newest announces: the window reads true time off the
    /// monotonic clock, which a leap second doesn't repeat or skip as Unix
    /// time does, so a reading past one may be a second out until a sample
    /// taken after it.
    pub(crate) fn now(&self) -> Result<Reading, ClockFault> {
        let now = self.time.moment();
        let window = self.window.lock();
        let drift = window.drift;
        window.newest.range(now, drift)?;
        let ranges = window
            .samples()
            .filter_map(|taken| taken.range(now, drift).ok());
        let (low, high) = meet(ranges).ok_or(ClockFault::Drifted)?;
        let reading = spanning(low, high)?;
        if window.leap.is_some_and(|leap| reading.latest >= leap) {
            return Err(ClockFault::Unsynchronized);
        }
        Ok(reading)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::OsTime;

    const MS: u64 = 1_000_000;

    fn sample(offset: i64, bound: u64) -> Sample {
        Sample { offset, bound }
    }

    #[test]
    fn a_step_holds_until_the_second_drop_then_decays_at_the_slew_rate() {
        let carry = Carry::default().next(8 * MS, false, 0);
        assert_eq!((carry.at(1_000 * MS), carry.drops), (8 * MS, 0));
        // No drop, or a drop with nothing carried, changes nothing.
        assert_eq!(carry.next(0, false, 10), carry);
        assert_eq!(Carry::default().next(0, true, 10), Carry::default());
        // The first drop may be from before the step: it doesn't decay.
        let once = carry.next(0, true, 10);
        assert_eq!((once.drops, once.decaying_since), (1, None));
        assert_eq!(once.at(1_000 * MS), 8 * MS);
        let twice = once.next(0, true, 20 * MS);
        assert_eq!(twice.decaying_since, Some(20 * MS));
        assert_eq!(twice.at(20 * MS), 8 * MS);
        // 48 ms at 83,333 ppm slews 3,999,984 ns of the 8 ms.
        assert_eq!(twice.at(68 * MS), 4_000_016);
        assert_eq!(twice.at(117 * MS), 0);
        // Drops during the decay don't restart it.
        assert_eq!(twice.next(0, true, 30 * MS), twice);
    }

    #[test]
    fn a_step_during_a_decay_adds_to_what_is_left() {
        let decaying = Carry {
            steps: 8 * MS,
            drops: 2,
            decaying_since: Some(0),
        };
        let carry = decaying.next(2 * MS, false, 48 * MS);
        assert_eq!(
            carry,
            Carry {
                steps: 4_000_016 + 2 * MS,
                drops: 0,
                decaying_since: None,
            }
        );
    }

    #[test]
    fn a_divergence_within_the_slack_is_noise() {
        assert_eq!(stepped(Ok(5 + 5), 5), 0);
        assert_eq!(stepped(Ok(5 + 6), 5), 6);
        assert_eq!(stepped(Ok(3), 5), 0);
        assert_eq!(stepped(Err(ClockFault::Jumped { by: -20 }), 5), 20);
        assert_eq!(stepped(Err(ClockFault::Unsynchronized), 5), 0);
    }

    #[test]
    fn the_wall_clock_reads_the_system_clock() {
        let system = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
        assert!(wall_nanos().abs_diff(saturate(system.as_nanos())) < 1_000_000_000);
    }

    #[test]
    fn a_system_clock_before_1970_reads_as_zero() {
        assert_eq!(since_epoch(UNIX_EPOCH - Duration::from_secs(1)), 0);
        // Windows keeps system time in 100 ns ticks.
        assert_eq!(since_epoch(UNIX_EPOCH + Duration::from_nanos(700)), 700);
    }

    /// A clock that reads from a script, one result per reading, and then
    /// keeps the last.
    struct Scripted(Mutex<Vec<Result<Reading, ClockFault>>>);

    impl Scripted {
        fn new(readings: &[Result<(u64, u64), ClockFault>]) -> Self {
            let readings = readings.iter().rev().map(|reading| {
                reading.map(|(earliest, latest)| Reading {
                    earliest: Nanos(earliest),
                    latest: Nanos(latest),
                })
            });
            Self(Mutex::new(readings.collect()))
        }

        fn left(&self) -> usize {
            self.0.lock().len()
        }
    }

    impl Clock for Scripted {
        fn now(&self) -> Result<Reading, ClockFault> {
            let mut script = self.0.lock();
            if script.len() > 1 {
                script.pop().unwrap()
            } else {
                script[0]
            }
        }

        fn wait(&self, until: Nanos) -> impl Future<Output = Result<(), ClockFault>> + Send {
            wait(self, until)
        }
    }

    /// Waits until `until`, failing a wait that doesn't end.
    async fn waited(clock: &Scripted, until: u64) -> Result<(), ClockFault> {
        let wait = clock.wait(Nanos(until));
        tokio::time::timeout(Duration::from_secs(1), wait)
            .await
            .expect("the wait ends")
    }

    #[tokio::test(start_paused = true)]
    async fn a_wait_sleeps_again_when_the_bound_grows_during_a_sleep() {
        let clock = Scripted::new(&[Ok((10, 20)), Ok((12, 30)), Ok((15, 40)), Ok((99, 99))]);
        assert_eq!(waited(&clock, 14).await, Ok(()));
        assert_eq!(clock.left(), 1);
        assert_eq!(clock.now().unwrap().earliest, Nanos(99));
    }

    #[tokio::test(start_paused = true)]
    async fn a_wait_until_the_earliest_time_sleeps() {
        let clock = Scripted::new(&[Ok((14, 20)), Ok((15, 20)), Ok((0, 0))]);
        assert_eq!(waited(&clock, 14).await, Ok(()));
        assert_eq!(clock.left(), 1);
    }

    #[tokio::test(start_paused = true)]
    async fn a_wait_until_a_passed_time_reads_once() {
        let clock = Scripted::new(&[Ok((15, 20)), Ok((0, 0))]);
        assert_eq!(waited(&clock, 14).await, Ok(()));
        assert_eq!(clock.left(), 1);
    }

    #[tokio::test(start_paused = true)]
    async fn a_fault_during_a_wait_ends_it() {
        let clock = Scripted::new(&[Ok((10, 20)), Err(ClockFault::Drifted)]);
        assert_eq!(waited(&clock, 14).await, Err(ClockFault::Drifted));
    }

    fn taken(wall: u64, monotonic: u64, offset: i64, bound: u64) -> Taken {
        Taken {
            sample: sample(offset, bound),
            at: Moment {
                wall,
                monotonic,
                uncertainty: 0,
            },
        }
    }

    #[test]
    fn a_pairs_slop_counts_both_bounds_and_both_uncertainties() {
        // True time minus monotonic time moves 1,000 ns over 1 s, give or
        // take 100 + 200 + 30 + 70 ns.
        let mut earlier = taken(7, 2, 500, 100);
        let mut later = taken(1_000_000_007, 1_000_000_002, 1_500, 200);
        earlier.at.uncertainty = 30;
        later.at.uncertainty = 70;
        assert_eq!(measure([earlier, later].iter()), Some((600, 1_400)));
    }

    #[test]
    fn the_window_measures_the_monotonic_clocks_rate() {
        // True time gains 1 ms on the monotonic clock every 100 s, 10 ppm,
        // measured within 1 ms.
        let second = 1_000_000_000;
        let samples: VecDeque<_> = (0..3)
            .map(|n| taken(n * 100 * second, n * 100 * second, (n * MS) as i64, MS))
            .collect();
        let drift = Drift::of(samples.iter());
        // Pairs 100 s apart allow -10..30 ppm; the pair 200 s apart, 0..20.
        assert_eq!(drift.measured, Some((0, 20_000)));
        // 20 ppm, half again, plus 20 ppm.
        assert_eq!(drift.allowance, 50_000);
    }

    #[test]
    fn the_rate_is_of_true_time_against_the_monotonic_clock() {
        // The system clock slews 1 ms ahead in 100 s while the offset to
        // true time shrinks by the same: true time keeps step with the
        // monotonic clock.
        let second = 1_000_000_000;
        let samples: VecDeque<_> = [
            taken(0, 0, 0, MS / 10),
            taken(100 * second + MS, 100 * second, -(MS as i64), MS / 10),
        ]
        .into();
        assert_eq!(Drift::of(samples.iter()).measured, Some((-2_000, 2_000)));
    }

    #[test]
    fn a_window_that_cant_measure_falls_back_to_500_ppm() {
        let one: VecDeque<_> = [taken(0, 0, 0, MS)].into();
        let unmeasured = Drift::UNMEASURED;
        assert_eq!(Drift::of(one.iter()), unmeasured);
        // Samples a moment apart can't beat 500 ppm.
        let close: VecDeque<_> = [taken(0, 0, 0, MS), taken(0, MS, 0, MS)].into();
        assert_eq!(Drift::of(close.iter()).allowance, MAX_DRIFT_PPB);
        // Pairs that don't agree, as when the rate changed.
        let second = 1_000_000_000;
        let changed: VecDeque<_> = [
            taken(0, 0, 0, 0),
            taken(0, 100 * second, 0, 0),
            taken(0, 200 * second, (50 * MS) as i64, 0),
        ]
        .into();
        assert_eq!(Drift::of(changed.iter()), unmeasured);
        // Samples taken at the same moment measure nothing.
        let same: VecDeque<_> = [taken(0, 5, 0, MS), taken(0, 5, 0, MS)].into();
        assert_eq!(Drift::of(same.iter()), unmeasured);
    }

    #[test]
    fn a_measured_rate_is_applied_only_over_the_span_it_measured() {
        // Eight samples 64 s apart, true time gaining 10 ppm on the
        // monotonic clock, each within 0.1 ms: measured over 448 s.
        let second = 1_000_000_000;
        let samples: VecDeque<_> = (0..8)
            .map(|n| {
                let at = n * 64 * second;
                taken(at, at, (n * 640_000) as i64, MS / 10)
            })
            .collect();
        let drift = Drift::of(samples.iter());
        assert_eq!(drift.baseline, 448 * second);
        assert!(drift.allowance < 100_000, "{drift:?}");
        // A thousand seconds after the newest: the measured allowance for
        // 448 s, then 500 ppm for the other 552 s.
        let newest = samples.back().unwrap();
        let later = Moment {
            wall: newest.at.wall + 1_000 * second,
            monotonic: newest.at.monotonic + 1_000 * second,
            uncertainty: 0,
        };
        let (low, high) = newest.range(later, drift).unwrap();
        let grown = drift_at(Duration::from_secs(448), drift.allowance)
            + drift_at(Duration::from_secs(552), MAX_DRIFT_PPB);
        assert_eq!(high - low, 2 * i128::from(MS / 10 + grown));
        assert_eq!(
            drift.grown(Duration::from_secs(100)),
            drift_at(Duration::from_secs(100), drift.allowance)
        );
        assert_eq!(Drift::UNMEASURED.grown(Duration::from_secs(2)), 1_000_000);
    }

    #[test]
    fn drift_at_a_rate_rounds_up() {
        assert_eq!(drift_at(Duration::from_secs(2), 50_000), 100_000);
        assert_eq!(drift_at(Duration::from_nanos(1), 1), 1);
        assert_eq!(drift_at(Duration::ZERO, MAX_DRIFT_PPB), 0);
        assert_eq!(drift_at(Duration::MAX, MAX_DRIFT_PPB), u64::MAX);
    }

    #[test]
    fn drift_is_500_parts_per_million() {
        assert_eq!(drift(Duration::from_secs(2)), 1_000_000);
        assert_eq!(drift(Duration::ZERO), 0);
        assert_eq!(drift(Duration::MAX), u64::MAX);
    }

    #[test]
    fn a_reading_saturates_at_both_ends() {
        let between = |earliest, latest| {
            Ok(Reading {
                earliest: Nanos(earliest),
                latest: Nanos(latest),
            })
        };
        assert_eq!(reading(10, 3), between(7, 13));
        assert_eq!(reading(2, 5), between(0, 7));
        assert_eq!(reading(u64::MAX - 1, 5), between(u64::MAX - 6, u64::MAX));
    }

    #[test]
    fn a_bound_past_a_second_is_unsynchronized() {
        assert!(reading(5 * MAX_BOUND, MAX_BOUND).is_ok());
        assert_eq!(
            reading(5 * MAX_BOUND, MAX_BOUND + 1),
            Err(ClockFault::Unsynchronized)
        );
        let max = i128::from(MAX_BOUND);
        assert!(spanning(0, 2 * max).is_ok());
        assert_eq!(spanning(0, 2 * max + 2), Err(ClockFault::Unsynchronized));
    }

    #[test]
    fn a_spanning_reading_clamps_to_u64() {
        let reading = spanning(-5, 7).unwrap();
        assert_eq!((reading.earliest, reading.latest), (Nanos(0), Nanos(7)));
        let late = i128::from(u64::MAX);
        let reading = spanning(late - 3, late + 3).unwrap();
        assert_eq!(
            (reading.earliest, reading.latest),
            (Nanos(u64::MAX - 3), Nanos(u64::MAX))
        );
    }

    #[test]
    fn a_step_past_10_ms_is_a_jump() {
        let max = i128::from(MAX_STEP);
        assert_eq!(step(max, 0, 0), Ok(MAX_STEP));
        assert_eq!(step(-max, 0, 0), Ok(MAX_STEP));
        assert_eq!(
            step(max + 1, 0, 0),
            Err(ClockFault::Jumped { by: 10_000_001 })
        );
        assert_eq!(
            step(-max - 1, 0, 0),
            Err(ClockFault::Jumped { by: -10_000_001 })
        );
        assert_eq!(
            step(i128::MAX, 0, 0),
            Err(ClockFault::Jumped { by: i64::MAX })
        );
        assert_eq!(
            step(i128::MIN + 1, 0, 0),
            Err(ClockFault::Jumped { by: i64::MIN })
        );
    }

    #[test]
    fn uncertain_moments_excuse_a_step_and_widen_the_bound() {
        let max = i128::from(MAX_STEP);
        assert_eq!(step(max + 3, 3, 0), Ok(MAX_STEP + 6));
        assert_eq!(
            step(max + 4, 3, 0),
            Err(ClockFault::Jumped { by: 10_000_004 })
        );
        assert_eq!(step(0, 3, 0), Ok(3));
        assert_eq!(step(0, u64::MAX, 0), Ok(u64::MAX));
    }

    #[test]
    fn a_divergence_within_the_drift_allowance_isnt_a_jump() {
        let max = i128::from(MAX_STEP);
        // Excused, but still widening the bound by its whole size.
        assert_eq!(step(max + 5, 0, 5), Ok(MAX_STEP + 5));
        assert_eq!(
            step(max + 6, 0, 5),
            Err(ClockFault::Jumped { by: 10_000_006 })
        );
        assert_eq!(
            step(max + 9, 3, 5),
            Err(ClockFault::Jumped { by: 10_000_009 })
        );
        assert_eq!(step(max + 8, 3, 5), Ok(MAX_STEP + 11));
    }

    #[test]
    fn a_wait_lasts_until_earliest_is_one_past() {
        let wait = |earliest, until| until_past(Nanos(earliest), Nanos(until));
        assert_eq!(wait(10, 14), Duration::from_nanos(5));
        assert_eq!(wait(14, 14), Duration::from_nanos(1));
        assert_eq!(wait(0, u64::MAX), Duration::from_nanos(u64::MAX));
    }

    #[test]
    fn a_sample_reads_off_the_monotonic_clock_and_widens_with_drift() {
        let at = |wall, monotonic, uncertainty| Moment {
            wall,
            monotonic,
            uncertainty,
        };
        let taken = Taken {
            sample: sample(100, 7),
            at: at(1_000, 500, 2),
        };
        // 10 µs on both clocks: drift adds 5 ns, and the two moments' 2 ns
        // and 3 ns of uncertainty add 5 more.
        assert_eq!(
            taken.range(at(11_000, 10_500, 3), Drift::UNMEASURED),
            Ok((11_083, 11_117))
        );
        // The system clock stepped 1 ms ahead: true time still follows the
        // monotonic clock, and the step widens the bound.
        assert_eq!(
            taken.range(at(1_011_000, 10_500, 3), Drift::UNMEASURED),
            Ok((11_083 - 1_000_000, 11_117 + 1_000_000))
        );
        assert_eq!(
            taken.range(at(1_000 + 11 * MS, 500, 0), Drift::UNMEASURED),
            Err(ClockFault::Jumped { by: 11_000_000 })
        );
        // A moment from before the sample counts no time as elapsed.
        assert_eq!(
            taken.range(at(1_000, 0, 0), Drift::UNMEASURED),
            Ok((1_091, 1_109))
        );
    }

    #[test]
    fn a_system_clock_slewed_against_the_monotonic_one_isnt_a_jump() {
        let taken = Taken {
            sample: sample(0, 0),
            at: Moment {
                wall: 0,
                monotonic: 0,
                uncertainty: 0,
            },
        };
        let after = |wall| Moment {
            wall,
            monotonic: 100 * 1_000 * MS,
            uncertainty: 0,
        };
        // A hundred seconds, with the system clock slewed 40 ms ahead of the
        // monotonic clock: drift allows 50 ms each way, so 100 ms apart.
        let slewed = 100 * 1_000 * MS + 40 * MS;
        let drifted = i128::from(drift(Duration::from_secs(100)));
        let (low, high) = taken.range(after(slewed), Drift::UNMEASURED).unwrap();
        assert_eq!(high - low, 2 * (drifted + i128::from(40 * MS)));
        let past = 100 * 1_000 * MS + 110 * MS + 1;
        assert!(matches!(
            taken.range(after(past), Drift::UNMEASURED),
            Err(ClockFault::Jumped { .. })
        ));
    }

    #[test]
    fn ranges_meet_where_they_all_overlap() {
        assert_eq!(meet([(0, 10), (5, 15), (-3, 8)]), Some((5, 8)));
        assert_eq!(meet([(0, 5), (5, 9)]), Some((5, 5)));
        assert_eq!(meet([(0, 4), (5, 9)]), None);
        assert_eq!(meet([]), None);
    }

    #[test]
    fn a_window_reads_where_its_samples_meet() {
        let sampled = Sampled::new(sample(0, 10 * MS), OsTime);
        assert!((20 * MS..21 * MS).contains(&sampled.now().unwrap().width()));
        sampled.add(sample(5 * MS as i64, 10 * MS)).unwrap();
        // [-10, 10] and [-5, 15] meet in [-5, 10].
        let now = sampled.now().unwrap();
        assert!((15 * MS..16 * MS).contains(&now.width()));
        assert!(now.earliest.0.abs_diff(wall_nanos()) < 10 * MS);
    }

    #[test]
    fn a_window_wont_read_once_true_time_may_be_past_a_leap_second() {
        let time = std::sync::Arc::new(crate::ManualTime::new(5_000 * MS));
        let taken = |at| Taken {
            sample: sample(0, MS),
            at,
        };
        // A reading's latest is 5,001 ms: the leap is a nanosecond on, then
        // at it.
        let sampled = Sampled::taking(
            taken(time.moment()),
            Some(Nanos(5_001 * MS + 1)),
            time.clone(),
        );
        assert!(sampled.now().is_ok());
        let sampled = Sampled::taking(taken(time.moment()), Some(Nanos(5_001 * MS)), time.clone());
        assert_eq!(sampled.now(), Err(ClockFault::Unsynchronized));
        // A sample from before the leap that announces none keeps it.
        sampled.take(taken(time.moment()), None).unwrap();
        assert_eq!(sampled.now(), Err(ClockFault::Unsynchronized));
        // One from the moment of the leap clears it, and the clock reads
        // again.
        time.advance(Duration::from_millis(1));
        sampled.take(taken(time.moment()), None).unwrap();
        assert!(sampled.now().is_ok());
    }

    #[test]
    fn a_sample_that_disagrees_resets_the_window() {
        let sampled = Sampled::new(sample(0, MS), OsTime);
        assert_eq!(
            sampled.add(sample(1_000 * MS as i64, MS)),
            Err(ClockFault::Drifted)
        );
        let now = sampled.now().unwrap();
        let ahead = wall_nanos() + 1_000 * MS;
        assert!(now.earliest.0.abs_diff(ahead) < 10 * MS, "{now:?}");
        assert!(now.width() < 3 * MS);
    }

    #[test]
    fn a_window_holds_the_last_eight_samples() {
        let sampled = Sampled::new(sample(0, MS), OsTime);
        for _ in 0..7 {
            sampled.add(sample(0, 100 * MS)).unwrap();
        }
        assert!(sampled.now().unwrap().width() < 3 * MS);
        sampled.add(sample(0, 100 * MS)).unwrap();
        assert!(sampled.now().unwrap().width() >= 200 * MS);
    }

    #[test]
    fn a_window_too_wide_is_unsynchronized() {
        let sampled = Sampled::new(sample(0, 2 * MAX_BOUND), OsTime);
        assert_eq!(sampled.now(), Err(ClockFault::Unsynchronized));
    }
}

/// The clocks against a model of true time: nodes whose clocks drift and
/// step within what a sample allows, and whose samples are honest.
#[cfg(test)]
mod simulation {
    use std::sync::Arc;

    use proptest::{collection::vec, prelude::*, test_runner::RngSeed};

    use super::*;
    use crate::ManualTime;

    const MS: i64 = 1_000_000;

    /// A fixed seed, so a failure reproduces from the seed proptest prints.
    fn config() -> ProptestConfig {
        ProptestConfig {
            rng_seed: RngSeed::Fixed(20_261_008),
            // A broken clock fails fast instead of shrinking for minutes.
            max_shrink_iters: 64,
            ..ProptestConfig::default()
        }
    }

    /// 2026-10-08T00:00:00Z.
    const START: i128 = 1_791_417_600_000_000_000;

    /// How far a node's monotonic clock may run from true time over
    /// `elapsed`, kept just inside the drift allowance.
    fn honest_drift(elapsed: u64) -> u64 {
        elapsed * 499 / 1_000_000
    }

    /// A node: its clocks, its sampling clock, and its drift, from -1 to 1
    /// of the allowance.
    struct Node {
        time: Arc<ManualTime>,
        clock: Sampled<Arc<ManualTime>>,
        drift: f64,
    }

    impl Node {
        /// A node whose system clock is `offset` behind true time `now`,
        /// sampled with an error of `error` (from -1 to 1) of `bound`.
        fn new(now: i128, offset: i64, bound: u64, error: f64, drift: f64) -> Self {
            let wall = u64::try_from(now - i128::from(offset)).unwrap();
            let time = Arc::new(ManualTime::new(wall));
            let clock = Sampled::new(sample(offset, bound, error), time.clone());
            Self { time, clock, drift }
        }

        /// True time passes `by` nanoseconds; this node's clocks count
        /// that, give or take its drift.
        fn pass(&self, by: u64) {
            let drift = (self.drift * honest_drift(by) as f64) as i64;
            self.time
                .advance(Duration::from_nanos(by.saturating_add_signed(drift)));
        }

        /// How far behind true time `now` the system clock is.
        fn offset(&self, now: i128) -> i64 {
            i64::try_from(now - i128::from(self.time.wall())).unwrap()
        }
    }

    fn sample(offset: i64, bound: u64, error: f64) -> Sample {
        Sample {
            offset: offset + (error * bound as f64) as i64,
            bound,
        }
    }

    #[derive(Clone, Debug)]
    enum Event {
        /// True time passes this many milliseconds.
        Pass(u64),
        /// The system clock steps this many nanoseconds.
        Step(i64),
        /// A fresh sample, with this error and bound.
        Resync(f64, u64),
    }

    fn events() -> impl Strategy<Value = Vec<Event>> {
        let event = prop_oneof![
            (0u64..600_000).prop_map(Event::Pass),
            (-12 * MS..12 * MS).prop_map(Event::Step),
            (-1.0..1.0, 1_000u64..100_000_000).prop_map(|(e, b)| Event::Resync(e, b)),
        ];
        vec(event, 1..30)
    }

    proptest! {
        #![proptest_config(config())]

        /// Every reading contains true time, or the clock reports why it
        /// can't: a step past 10 ms since its newest sample, or a bound
        /// past a second. Honest samples never disagree.
        #[test]
        fn a_reading_contains_true_time(
            offset in -10_000 * MS..10_000 * MS,
            bound in 1_000u64..100_000_000,
            error in -1.0..1.0f64,
            drift in -1.0..1.0f64,
            events in events(),
        ) {
            let mut now = START;
            let node = Node::new(now, offset, bound, error, drift);
            let mut stepped = 0i64;
            // The newest sample's bound, and the monotonic time it was
            // taken at. The reading is no wider than this sample allows.
            let mut newest = (bound, node.time.monotonic());
            for event in events {
                match event {
                    Event::Pass(ms) => {
                        node.pass(ms * 1_000_000);
                        now += i128::from(ms) * 1_000_000;
                    }
                    Event::Step(by) => {
                        node.time.step(by);
                        stepped += by;
                    }
                    Event::Resync(error, bound) => {
                        let fresh = sample(node.offset(now), bound, error);
                        prop_assert_eq!(node.clock.add(fresh), Ok(()));
                        stepped = 0;
                        newest = (bound, node.time.monotonic());
                    }
                }
                // The newest sample's bound now: drift since it at 500 ppm,
                // plus the steps since it. Narrower samples only narrow it.
                let elapsed = node.time.monotonic() - newest.1;
                // Each drift term rounds up, and a measured allowance adds a second.
                let allowed = newest.0 + (elapsed * 500).div_ceil(1_000_000) + 1 + stepped.unsigned_abs();
                // A step faults only past 10 ms plus twice the drift allowance.
                let jumps = MAX_STEP + 2 * (elapsed * 500 / 1_000_000);
                match node.clock.now() {
                    Ok(reading) => {
                        prop_assert!(stepped.unsigned_abs() <= jumps);
                        let width = reading.width();
                        prop_assert!(width <= 2 * allowed, "{width} > 2 * {allowed}");
                        let (earliest, latest) = (reading.earliest.0, reading.latest.0);
                        prop_assert!(i128::from(earliest) <= now && now <= i128::from(latest));
                    }
                    Err(ClockFault::Jumped { by }) => {
                        prop_assert!(stepped.unsigned_abs() > jumps);
                        prop_assert_eq!(by, stepped);
                    }
                    Err(ClockFault::Unsynchronized) => {
                        prop_assert!(stepped.unsigned_abs() <= jumps);
                        prop_assert!(allowed > MAX_BOUND, "{allowed} is within a second");
                    }
                    Err(other) => prop_assert!(false, "{other:?}"),
                }
            }
        }

        /// Waits across nodes, with events that overlap: each event is
        /// stamped with its node's `latest` when it starts, and ends once
        /// that node's earliest time passes the stamp. For every pair where
        /// one event starts after the other ends, the later event has the
        /// greater stamp, whichever nodes they run on.
        #[test]
        fn a_later_event_gets_a_later_stamp(
            nodes in vec(
                (-10_000 * MS..10_000 * MS, 1_000u64..50_000_000, -1.0..1.0f64, -1.0..1.0f64),
                2..5,
            ),
            history in vec(prop_oneof![
                (0usize..5).prop_map(Some),
                Just(None),
            ], 2..40),
        ) {
            let mut now = START;
            let nodes: Vec<_> = nodes
                .into_iter()
                .map(|(offset, bound, error, drift)| Node::new(now, offset, bound, error, drift))
                .collect();
            // Each event: its node, stamp, start, and end.
            let mut events: Vec<(usize, Nanos, i128, Option<i128>)> = Vec::new();
            let settle = |now: i128, events: &mut Vec<(usize, Nanos, i128, Option<i128>)>| {
                for (node, stamp, _, ended) in events.iter_mut() {
                    if ended.is_none() && nodes[*node].clock.now().unwrap().earliest > *stamp {
                        *ended = Some(now);
                    }
                }
            };
            for event in history.into_iter().map(Some).chain(std::iter::repeat_n(None, 200)) {
                match event {
                    Some(Some(pick)) => {
                        let node = pick % nodes.len();
                        let stamp = nodes[node].clock.now().unwrap().latest;
                        events.push((node, stamp, now, None));
                    }
                    // A millisecond of true time passes on every node.
                    Some(None) | None => {
                        for node in &nodes {
                            node.pass(1_000_000);
                        }
                        now += 1_000_000;
                    }
                }
                settle(now, &mut events);
            }
            for (_, earlier, _, ended) in &events {
                let ended = ended.expect("every event ends");
                for (_, later, started, _) in &events {
                    if *started >= ended {
                        prop_assert!(later > earlier, "{later:?} started after {earlier:?}");
                    }
                }
            }
        }
    }

    /// A node whose monotonic clock runs at `rate` parts per billion
    /// against true time, which a test may change as it goes.
    struct Wandering {
        time: Arc<ManualTime>,
        clock: Sampled<Arc<ManualTime>>,
        rate: i64,
        /// True time, in nanoseconds since the Unix epoch.
        now: i128,
    }

    impl Wandering {
        fn new(rate: i64) -> Self {
            let now = START;
            let time = Arc::new(ManualTime::new(u64::try_from(now).unwrap()));
            let clock = Sampled::new(
                Sample {
                    offset: 0,
                    bound: MS as u64,
                },
                time.clone(),
            );
            Self {
                time,
                clock,
                rate,
                now,
            }
        }

        /// True time passes `by` nanoseconds; the monotonic and system
        /// clocks count it at the node's rate.
        fn pass(&mut self, by: u64) {
            let counted = i128::from(by) + i128::from(by) * i128::from(self.rate) / 1_000_000_000;
            self.time
                .advance(Duration::from_nanos(u64::try_from(counted).unwrap()));
            self.now += i128::from(by);
        }

        /// An honest sample, off by `error` (from -1 to 1) of its 1 ms bound.
        fn resync(&self, error: f64) -> Result<(), ClockFault> {
            let offset = i64::try_from(self.now - i128::from(self.time.wall())).unwrap();
            self.clock.add(sample(offset, MS as u64, error))
        }

        /// Whether the reading now contains true time, or the fault.
        fn contains_truth(&self) -> Result<bool, ClockFault> {
            let reading = self.clock.now()?;
            let (earliest, latest) = (i128::from(reading.earliest.0), i128::from(reading.latest.0));
            Ok(earliest <= self.now && self.now <= latest)
        }
    }

    proptest! {
        #![proptest_config(config())]

        /// The measured allowance holds while the rate wanders by up to
        /// half the floor over a window: through steady syncs, readings
        /// between them, and outages past the measurement's span.
        #[test]
        fn a_reading_contains_true_time_while_the_rate_wanders(
            rate in -400_000i64..400_000,
            steps in vec((-1.0..1.0f64, -1.0..1.0f64, 0u32..6), 10..40),
        ) {
            let mut node = Wandering::new(rate);
            // 64 s a step, so a window is eight steps: wander by at most
            // 10 ppm over eight, 1.25 ppm a step.
            let poll = 64 * 1_000_000_000u64;
            for (wander, error, outage) in steps {
                node.rate += (wander * 1_250.0) as i64;
                for _ in 0..=outage {
                    node.pass(poll / 2);
                    prop_assert!(node.contains_truth().unwrap_or(true));
                    node.pass(poll / 2);
                    prop_assert!(node.contains_truth().unwrap_or(true));
                }
                prop_assert_eq!(node.resync(error), Ok(()));
                prop_assert_eq!(node.contains_truth(), Ok(true));
            }
        }
    }

    /// A rate that changes well past the floor is caught: a reading misses
    /// true time between syncs, and the next sample doesn't overlap the
    /// window, so the window starts over at 500 ppm.
    #[test]
    fn a_rate_that_changes_past_the_floor_is_caught() {
        let mut node = Wandering::new(0);
        let poll = 64 * 1_000_000_000u64;
        for _ in 0..8 {
            node.pass(poll);
            node.resync(0.0).unwrap();
        }
        assert!(node.clock.drift().allowance < MAX_DRIFT_PPB);
        node.rate = 300_000;
        node.pass(300 * 1_000_000_000);
        assert_eq!(node.contains_truth(), Ok(false));
        assert_eq!(node.resync(0.0), Err(ClockFault::Drifted));
        assert_eq!(node.clock.drift(), Drift::UNMEASURED);
    }

    /// The same order fails for a node whose sample claims less error than
    /// it has: its stamps can fall behind events that already ended.
    #[test]
    fn a_node_outside_its_bound_can_stamp_an_earlier_time() {
        let now = START;
        let honest = Node::new(now, 0, MS as u64, 0.0, 0.0);
        // 50 ms behind, sampled as if exact, with a 1 ms bound.
        let liar = Node::new(now, 50 * MS, MS as u64, -50.0, 0.0);
        let stamped = honest.clock.now().unwrap();
        for _ in 0..10 {
            honest.pass(1_000_000);
            liar.pass(1_000_000);
        }
        assert!(honest.clock.now().unwrap().earliest > stamped.latest);
        let later = liar.clock.now().unwrap();
        assert!(later.latest < stamped.latest, "{later:?} {stamped:?}");
    }
}
