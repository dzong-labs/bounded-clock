use std::{
    collections::VecDeque,
    time::{Duration, SystemTime, UNIX_EPOCH},
};

use parking_lot::Mutex;

use crate::{Clock, ClockFault, Leap, Nanos, Reading};

use crate::{Moment, TimeSource};

const MAX_DRIFT_PPM: u64 = 500;

// A5 bounds drift per unit of actual time, but bounds grow over unslewed time,
// which may run slow by that much: ρ / (1 − ρ), rounded up.
pub(crate) const MAX_DRIFT_PPB: u64 =
    (MAX_DRIFT_PPM * 1_000_000_000).div_ceil(1_000_000 - MAX_DRIFT_PPM);

// A5 holds actual time per unit of unslewed time within 1 / (1 + ρ) and
// 1 / (1 − ρ), rounded here toward the rate of 0: a range rounded outward that
// misses these whole ppb misses the limits themselves.
const FASTEST_PPB: i64 = (MAX_DRIFT_PPM * 1_000_000_000 / (1_000_000 - MAX_DRIFT_PPM)) as i64;
const SLOWEST_PPB: i64 = -((MAX_DRIFT_PPM * 1_000_000_000 / (1_000_000 + MAX_DRIFT_PPM)) as i64);

pub(crate) const MAX_BOUND: u64 = 1_000_000_000;

const MAX_STEP: u64 = 10_000_000;

const WINDOW: usize = 8;
pub(crate) const SECOND: u64 = 1_000_000_000;

pub(crate) fn wall_nanos() -> u64 {
    since_epoch(system_now())
}

fn system_now() -> SystemTime {
    #[cfg(test)]
    if let Some(since) = crate::time::host::read(crate::time::host::Source::System) {
        return UNIX_EPOCH + since;
    }
    SystemTime::now()
}

fn since_epoch(time: SystemTime) -> u64 {
    time.duration_since(UNIX_EPOCH)
        .map_or(0, |since| saturate(since.as_nanos()))
}

pub(crate) fn saturate(nanos: u128) -> u64 {
    u64::try_from(nanos).unwrap_or(u64::MAX)
}

pub(crate) fn drift(elapsed: Duration) -> u64 {
    drift_at(elapsed, MAX_DRIFT_PPB)
}

// The system clock's slew against the monotonic clock, not A5's drift against actual time.
const EXCUSED_SLEW_PPM: u128 = 500;

fn excused(elapsed: Duration) -> u64 {
    saturate(elapsed.as_nanos() * EXCUSED_SLEW_PPM / 1_000_000).saturating_mul(2)
}

const MARGIN_PERCENT: u64 = 50;

const FLOOR_PPB: u64 = 20_000;

pub(crate) fn drift_at(elapsed: Duration, ppb: u64) -> u64 {
    saturate((elapsed.as_nanos() * u128::from(ppb)).div_ceil(1_000_000_000))
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Drift {
    pub measured: Option<(i64, i64)>,
    pub allowance: u64,
    pub baseline: u64,
}

impl Drift {
    pub(crate) const UNMEASURED: Self = Self {
        measured: None,
        allowance: MAX_DRIFT_PPB,
        baseline: 0,
    };

    fn breaks_limit(&self) -> bool {
        self.measured
            .is_some_and(|(low, high)| low > FASTEST_PPB || high < SLOWEST_PPB)
    }

    pub(crate) fn grown(&self, elapsed: Duration) -> u64 {
        let baseline = Duration::from_nanos(self.baseline);
        let measured = drift_at(elapsed.min(baseline), self.allowance);
        let beyond = drift_at(elapsed.saturating_sub(baseline), MAX_DRIFT_PPB);
        measured.saturating_add(beyond)
    }

    fn of<'a>(samples: impl Iterator<Item = &'a Taken> + Clone) -> Self {
        let Some(measured) = measure(samples.clone()) else {
            return Self::UNMEASURED;
        };
        let measured = Some(measured);
        let span = |taken: Option<&Taken>| taken.map_or(0, |taken| taken.at.unslewed);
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

fn measure<'a>(samples: impl Iterator<Item = &'a Taken> + Clone) -> Option<(i128, i128)> {
    let offset = |taken: &Taken| {
        i128::from(taken.at.wall) + i128::from(taken.sample.offset) - i128::from(taken.at.unslewed)
    };
    let mut pairs = Vec::new();
    for (at, later) in samples.clone().enumerate() {
        for earlier in samples.clone().take(at) {
            let span = i128::from(later.at.unslewed) - i128::from(earlier.at.unslewed);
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

pub(crate) fn reading(at: u64, bound: u64) -> Result<Reading, ClockFault> {
    if bound > MAX_BOUND {
        return Err(ClockFault::Unsynchronized);
    }
    Ok(Reading {
        earliest: Nanos(at.saturating_sub(bound)),
        latest: Nanos(at.saturating_add(bound)),
    })
}

pub(crate) fn step(step: i128, slack: u64, excused: u64) -> Result<u64, ClockFault> {
    let size = step.unsigned_abs();
    if size > u128::from(MAX_STEP) + u128::from(slack) + u128::from(excused) {
        return Err(ClockFault::Jumped {
            by: clamp_i64(step),
        });
    }
    Ok(saturate(size).saturating_add(slack))
}

pub(crate) fn nanos(elapsed: Duration) -> i128 {
    i128::from(saturate(elapsed.as_nanos()))
}

pub(crate) fn until_past(earliest: Nanos, until: Nanos) -> Duration {
    Duration::from_nanos(until.0.saturating_sub(earliest.0).saturating_add(1))
}

pub(crate) async fn wait(clock: &(impl Clock + Sync), until: Nanos) -> Result<(), ClockFault> {
    loop {
        let earliest = clock.now()?.earliest;
        if earliest > until {
            return Ok(());
        }
        tokio::time::sleep(until_past(earliest, until)).await;
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub(crate) struct Floor {
    earliest: Nanos,
    regressed: bool,
}

impl Floor {
    pub(crate) fn peek(self, raw: Reading) -> Result<Reading, ClockFault> {
        // Once faulted, `latest` reaching the floor isn't enough: the floor
        // may still be past actual time.
        let reached = if self.regressed {
            raw.earliest
        } else {
            raw.latest
        };
        if reached < self.earliest {
            return Err(ClockFault::Regressed {
                by: self.earliest.0.saturating_sub(raw.earliest.0),
            });
        }
        Ok(Reading {
            earliest: raw.earliest.max(self.earliest),
            ..raw
        })
    }

    pub(crate) fn hold(&mut self, raw: Reading) -> Result<Reading, ClockFault> {
        let held = self.peek(raw);
        self.regressed = held.is_err();
        if let Ok(reading) = held {
            self.earliest = reading.earliest;
        }
        held
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[cfg_attr(not(target_os = "linux"), allow(dead_code))]
pub(crate) struct Carry {
    steps: u64,
    since: u64,
}

#[cfg_attr(not(target_os = "linux"), allow(dead_code))]
impl Carry {
    pub(crate) fn steps(self) -> u64 {
        self.steps
    }

    pub(crate) fn since(self) -> u64 {
        self.since
    }

    pub(crate) fn next(self, size: u64, now: u64) -> Self {
        if size == 0 {
            return self;
        }
        Self {
            steps: self.steps.saturating_add(size),
            // Never back, so no later step releases sooner than a suspend,
            // carried from its moment's latest end, would.
            since: self.since.max(now),
        }
    }

    // The step left in the system clock is at most the distance to the
    // reading's far edge plus `margin`, the error that wasn't the step's. On
    // its own, since chrony can slew that error out and shrink its bound
    // before it has measured the step.
    pub(crate) fn covering(self, reading: Reading, wall: u64, margin: u64, now: u64) -> Self {
        let after = reading.latest.0.saturating_sub(wall);
        let before = wall.saturating_sub(reading.earliest.0);
        let reach = after.max(before).saturating_add(margin);
        self.next(reach.saturating_sub(self.steps), now)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Sample {
    pub(crate) offset: i64,
    pub(crate) bound: u64,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kinds {
    Inserted,
    Deleted,
    Either,
}

impl Kinds {
    fn with(self, other: Self) -> Self {
        if self == other { self } else { Self::Either }
    }
}

impl From<Leap> for Kinds {
    fn from(leap: Leap) -> Self {
        match leap {
            Leap::Insert => Self::Inserted,
            Leap::Delete => Self::Deleted,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct LeapSecond {
    month_end: u64,
    kinds: Kinds,
}

impl LeapSecond {
    pub(crate) fn of_kinds(month_end: u64, kinds: &[Leap]) -> Option<Self> {
        let kinds = kinds.iter().copied().map(Kinds::from).reduce(Kinds::with)?;
        Some(Self { month_end, kinds })
    }

    pub(crate) fn last_second(&self) -> Nanos {
        Nanos(self.month_end.saturating_sub(SECOND))
    }

    pub(crate) fn passed_by(&self, earliest: Nanos) -> bool {
        let past = match self.kinds {
            Kinds::Deleted => self.last_second(),
            Kinds::Inserted | Kinds::Either => Nanos(self.month_end),
        };
        earliest >= past
    }

    fn joined(self, pending: Self) -> Self {
        if self.month_end == pending.month_end {
            Self {
                kinds: self.kinds.with(pending.kinds),
                ..self
            }
        } else {
            self
        }
    }

    fn unix_steps(self) -> impl Iterator<Item = (Nanos, i128)> {
        let second = i128::from(SECOND);
        [
            (self.kinds != Kinds::Deleted).then_some((self.last_second(), -second)),
            (self.kinds != Kinds::Inserted).then_some((Nanos(self.month_end), second)),
        ]
        .into_iter()
        .flatten()
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Taken {
    pub(crate) sample: Sample,
    pub(crate) at: Moment,
}

impl Taken {
    pub(crate) fn earliest(&self) -> Nanos {
        Nanos(self.middle().saturating_sub(self.sample.bound))
    }

    pub(crate) fn latest(&self) -> Nanos {
        Nanos(self.middle().saturating_add(self.sample.bound))
    }

    fn middle(&self) -> u64 {
        self.at.wall.saturating_add_signed(self.sample.offset)
    }

    fn range(&self, now: Moment, drifting: Drift) -> Result<(i128, i128), ClockFault> {
        // Both clocks count a suspend only as well as the kernel puts it, which
        // no drift allowance covers.
        if self.at.suspended_before(now) {
            return Err(ClockFault::Unsynchronized);
        }
        let elapsed = Duration::from_nanos(now.unslewed.saturating_sub(self.at.unslewed));
        // Slewed as the system clock is, so a slew isn't taken for a jump.
        let counted = Duration::from_nanos(now.monotonic.saturating_sub(self.at.monotonic));
        let moved = i128::from(now.wall) - i128::from(self.at.wall);
        let slack = self.at.uncertainty.saturating_add(now.uncertainty);
        let widen = step(moved - nanos(counted), slack, excused(counted))?;
        let center = i128::from(self.at.wall) + i128::from(self.sample.offset) + nanos(elapsed);
        let drifted = drifting.grown(elapsed);
        let bound = i128::from(self.sample.bound) + i128::from(drifted) + i128::from(widen);
        Ok((center - bound, center + bound))
    }
}

pub(crate) fn meet(ranges: impl IntoIterator<Item = (i128, i128)>) -> Option<(i128, i128)> {
    let (low, high) = ranges
        .into_iter()
        .reduce(|(low, high), (l, h)| (low.max(l), high.min(h)))?;
    (low <= high).then_some((low, high))
}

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

#[derive(Debug)]
pub(crate) struct Sampled<T> {
    time: T,
    state: Mutex<State>,
}

#[derive(Debug)]
struct State {
    window: Window,
    floor: Floor,
    resets: u64,
}

#[derive(Clone, Copy, Debug)]
#[cfg_attr(not(target_os = "linux"), allow(dead_code))]
pub(crate) struct Unfloored {
    pub(crate) at: Moment,
    pub(crate) reading: Result<Reading, ClockFault>,
    pub(crate) resets: u64,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Agreement {
    AsIs,
    Moved,
    Both,
    Neither,
}

#[derive(Clone, Copy, Debug)]
struct Leaps {
    pending: Option<LeapSecond>,
    passed: Option<u64>,
}

impl Leaps {
    fn may_be_past(&self, latest: Nanos) -> bool {
        self.pending
            .is_some_and(|leap| latest >= leap.last_second())
    }

    fn judge(
        self,
        fresh: &Taken,
        announced: Option<LeapSecond>,
        agrees_moved_by: impl Fn(i128) -> bool,
    ) -> (Self, Agreement, bool) {
        let as_is = agrees_moved_by(0);
        let moved = |back: bool| {
            self.pending
                .into_iter()
                .flat_map(LeapSecond::unix_steps)
                .any(|(from, by)| {
                    by.is_negative() == back && fresh.latest() >= from && agrees_moved_by(by)
                })
        };
        let back = moved(true);
        let agreement = match (as_is, back || moved(false)) {
            (true, false) => Agreement::AsIs,
            (false, true) => Agreement::Moved,
            (true, true) => Agreement::Both,
            (false, false) => Agreement::Neither,
        };
        let past = agreement == Agreement::Moved
            || self
                .pending
                .is_some_and(|pending| pending.passed_by(fresh.earliest()));
        let passed = if past {
            self.pending.map(|pending| pending.month_end)
        } else {
            self.passed
        };
        let pending = [announced, self.pending.filter(|_| !past)]
            .into_iter()
            .flatten()
            .reduce(LeapSecond::joined)
            .filter(|leap| passed != Some(leap.month_end));
        (Self { pending, passed }, agreement, past && back)
    }
}

#[derive(Debug)]
struct Window {
    older: VecDeque<Taken>,
    newest: Taken,
    drift: Drift,
    leaps: Leaps,
}

impl Window {
    fn of(older: VecDeque<Taken>, newest: Taken, leaps: Leaps) -> Self {
        let drift = Drift::of(older.iter().chain([&newest]));
        Self {
            older,
            newest,
            drift,
            leaps,
        }
    }

    fn samples(&self) -> impl Iterator<Item = &Taken> {
        self.older.iter().chain([&self.newest])
    }

    fn read(&self, now: Moment) -> Result<Reading, ClockFault> {
        let drift = self.drift;
        let newest = self.newest.range(now, drift)?;
        if drift.breaks_limit() {
            return Err(ClockFault::Drifted);
        }
        let older = self
            .older
            .iter()
            .filter_map(|taken| taken.range(now, drift).ok());
        let (low, high) = meet(older.chain([newest])).ok_or(ClockFault::Drifted)?;
        let reading = spanning(low, high)?;
        if self.leaps.may_be_past(reading.latest) {
            return Err(ClockFault::Unsynchronized);
        }
        Ok(reading)
    }
}

impl<T: TimeSource> Sampled<T> {
    #[cfg(test)]
    pub(crate) fn new(sample: Sample, time: T) -> Self {
        let at = time.moment();
        Self::taking(Taken { sample, at }, None, time)
    }

    pub(crate) fn taking(first: Taken, leap: Option<LeapSecond>, time: T) -> Self {
        let leaps = Leaps {
            pending: leap,
            passed: None,
        };
        Self {
            time,
            state: Mutex::new(State {
                window: Window::of(VecDeque::new(), first, leaps),
                floor: Floor::default(),
                resets: 0,
            }),
        }
    }

    #[cfg_attr(not(target_os = "linux"), allow(dead_code))]
    pub(crate) fn unfloored(&self) -> Unfloored {
        let state = self.state.lock();
        let at = self.time.moment();
        Unfloored {
            at,
            reading: state.window.read(at),
            resets: state.resets,
        }
    }

    pub(crate) fn drift(&self) -> Drift {
        self.state.lock().window.drift
    }

    pub(crate) fn since_newest(&self) -> Duration {
        let newest = self.state.lock().window.newest;
        Duration::from_nanos(self.time.unslewed().saturating_sub(newest.at.unslewed))
    }

    pub(crate) fn time(&self) -> &T {
        &self.time
    }

    #[cfg(test)]
    pub(crate) fn add(&self, sample: Sample) -> Result<(), ClockFault> {
        let at = self.time.moment();
        self.take(Taken { sample, at }, None)
    }

    pub(crate) fn take(&self, fresh: Taken, leap: Option<LeapSecond>) -> Result<(), ClockFault> {
        let mut state = self.state.lock();
        let window = &state.window;
        let drift = window.drift;
        let (mut samples, earlier): (VecDeque<Taken>, Vec<_>) = window
            .samples()
            .filter_map(|taken| Some((*taken, taken.range(fresh.at, drift).ok()?)))
            .unzip();
        let ours = fresh.range(fresh.at, drift)?;
        let agrees_moved_by = |unix_step: i128| {
            let moved = earlier
                .iter()
                .map(|&(low, high)| (low + unix_step, high + unix_step));
            meet(moved.chain([ours])).is_some()
        };
        let (leaps, agreement, repeated) = window.leaps.judge(&fresh, leap, agrees_moved_by);
        if samples.len() == WINDOW {
            samples.pop_front();
        }
        let mut next = Window::of(samples, fresh, leaps);
        let restarts = match agreement {
            Agreement::AsIs => false,
            // Alone, the fresh sample would be unmeasured and read again.
            Agreement::Neither => !next.drift.breaks_limit(),
            Agreement::Moved | Agreement::Both => true,
        };
        if restarts {
            next = Window::of(VecDeque::new(), fresh, leaps);
        }
        let broken = next.drift.breaks_limit();
        state.window = next;
        // Unix time repeats a second at an inserted leap, so the floor may be
        // ahead of it.
        if repeated {
            state.floor = Floor::default();
            state.resets += 1;
        }
        if agreement == Agreement::Neither || broken {
            Err(ClockFault::Drifted)
        } else {
            Ok(())
        }
    }

    pub(crate) fn now(&self) -> Result<Reading, ClockFault> {
        // The moment is taken under the lock: one taken before it could be
        // older than a reading the floor already holds.
        let mut state = self.state.lock();
        let raw = state.window.read(self.time.moment())?;
        state.floor.hold(raw)
    }

    pub(crate) fn peek(&self) -> Result<Reading, ClockFault> {
        let state = self.state.lock();
        state.floor.peek(state.window.read(self.time.moment())?)
    }
}

#[cfg(kani)]
pub(crate) mod verification {
    use super::*;

    // As in ntp/packet.rs: free 64-bit inputs, or a symbolic elapsed time,
    // take the solver past five minutes.
    pub(crate) fn near<const N: usize>(edges: [i128; N]) -> i128 {
        let at: usize = kani::any();
        kani::assume(at < N);
        edges[at] + i128::from(kani::any::<i8>())
    }

    pub(crate) fn fits<T: TryFrom<i128>>(value: i128) -> T {
        let value = T::try_from(value).ok();
        kani::assume(value.is_some());
        value.unwrap()
    }

    const U64_MAX: i128 = u64::MAX as i128;

    fn drift_at(elapsed: i128, ppb: u64) -> i128 {
        ((elapsed * i128::from(ppb) + 999_999_999) / 1_000_000_000).min(U64_MAX)
    }

    fn grown(drift: Drift, elapsed: i128) -> i128 {
        let baseline = i128::from(drift.baseline);
        let measured = drift_at(elapsed.min(baseline), drift.allowance);
        let beyond = drift_at((elapsed - baseline).max(0), MAX_DRIFT_PPB);
        (measured + beyond).min(U64_MAX)
    }

    fn range(taken: &Taken, now: Moment, drift: Drift) -> Option<(i128, i128)> {
        if taken.at.suspended_at_most < now.suspended_at_least
            || now.suspended_at_most < taken.at.suspended_at_least
        {
            return None;
        }
        let elapsed = (i128::from(now.unslewed) - i128::from(taken.at.unslewed)).max(0);
        let counted = (i128::from(now.monotonic) - i128::from(taken.at.monotonic)).max(0);
        let jump = i128::from(now.wall) - i128::from(taken.at.wall) - counted;
        let slack = (i128::from(taken.at.uncertainty) + i128::from(now.uncertainty)).min(U64_MAX);
        let excused = (2 * (counted * 500 / 1_000_000).min(U64_MAX)).min(U64_MAX);
        if i128::from(MAX_STEP) + slack + excused < jump.abs() {
            return None;
        }
        let widen = (jump.abs().min(U64_MAX) + slack).min(U64_MAX);
        let center = i128::from(taken.at.wall) + i128::from(taken.sample.offset) + elapsed;
        let bound = i128::from(taken.sample.bound) + grown(drift, elapsed) + widen;
        Some((center - bound, center + bound))
    }

    fn matches_the_model(to: u64, slewed: u64, drift: Drift) {
        let taken = far(0);
        let uncertainty: u64 = fits(near([0, U64_MAX]));
        let counted = i128::from(slewed);
        let slack = (i128::from(taken.at.uncertainty) + i128::from(uncertainty)).min(U64_MAX);
        let limit =
            i128::from(MAX_STEP) + slack + i128::from(excused(Duration::from_nanos(slewed)));
        let unmoved = i128::from(taken.at.wall) + counted;
        let now = Moment {
            wall: fits(near([
                0,
                unmoved - limit,
                unmoved,
                unmoved + limit,
                U64_MAX,
            ])),
            monotonic: slewed,
            unslewed: to,
            uncertainty,
            suspended_at_most: fits(near([0])),
            suspended_at_least: fits(near([0])),
        };
        assert_eq!(taken.range(now, drift).ok(), range(&taken, now, drift));
    }

    macro_rules! range_harnesses {
        ($($name:ident: $to:expr, $slewed:expr, $drift:expr),*) => {$(
            #[kani::proof]
            fn $name() {
                matches_the_model($to, $slewed, $drift);
            }
        )*};
    }

    const MEASURED: Drift = Drift {
        measured: None,
        allowance: FLOOR_PPB,
        baseline: 32_000_000_000,
    };

    range_harnesses!(
        range_at_once: 0, 0, Drift::UNMEASURED,
        range_over_a_nanosecond: 1, 1, Drift::UNMEASURED,
        range_over_a_poll: 64_000_000_000, 64_000_000_000, Drift::UNMEASURED,
        range_over_a_poll_past_a_measured_baseline: 64_000_000_000, 64_000_000_000, MEASURED,
        range_over_a_poll_slewed_slow: 64_000_000_000, 58_666_667_000, MEASURED,
        range_over_a_poll_slewed_fast: 64_000_000_000, 69_333_333_000, MEASURED,
        range_over_the_whole_range: u64::MAX, u64::MAX, Drift::UNMEASURED
    );

    fn pair(earlier: &Taken, later: &Taken) -> Option<(i128, i128)> {
        let span = i128::from(later.at.unslewed) - i128::from(earlier.at.unslewed);
        if span <= 0 {
            return None;
        }
        let offset = |taken: &Taken| {
            i128::from(taken.at.wall) + i128::from(taken.sample.offset)
                - i128::from(taken.at.unslewed)
        };
        let moved = offset(later) - offset(earlier);
        let slop = i128::from(earlier.sample.bound)
            + i128::from(later.sample.bound)
            + i128::from(earlier.at.uncertainty)
            + i128::from(later.at.uncertainty);
        let floor = |nanos: i128| nanos.div_euclid(span);
        Some((
            floor(1_000_000_000 * (moved - slop)),
            -floor(1_000_000_000 * -(moved + slop)),
        ))
    }

    fn drift_of(samples: &[Taken]) -> Drift {
        let mut met: Option<(i128, i128)> = None;
        for (at, later) in samples.iter().enumerate() {
            for earlier in &samples[..at] {
                if let Some((low, high)) = pair(earlier, later) {
                    met = Some(met.map_or((low, high), |(l, h)| (l.max(low), h.min(high))));
                }
            }
        }
        let Some((low, high)) = met.filter(|&(low, high)| low <= high) else {
            return Drift::UNMEASURED;
        };
        let worst = low.abs().max(high.abs()).min(U64_MAX);
        let margined = (worst * i128::from(100 + MARGIN_PERCENT)).min(U64_MAX) / 100;
        let allowance = (margined + i128::from(FLOOR_PPB))
            .min(U64_MAX)
            .min(i128::from(MAX_DRIFT_PPB));
        let unslewed = |taken: Option<&Taken>| taken.map_or(0, |taken| taken.at.unslewed);
        let baseline = i128::from(unslewed(samples.last())) - i128::from(unslewed(samples.first()));
        Drift {
            measured: Some((clamp_i64(low), clamp_i64(high))),
            allowance: fits(allowance),
            baseline: fits(baseline.max(0)),
        }
    }

    fn far(unslewed: u64) -> Taken {
        Taken {
            sample: Sample {
                offset: fits(near([i64::MIN.into(), 0, i64::MAX.into()])),
                bound: fits(near([0, U64_MAX])),
            },
            at: Moment {
                wall: fits(near([0, U64_MAX])),
                monotonic: unslewed,
                unslewed,
                uncertainty: fits(near([0, U64_MAX])),
                suspended_at_most: fits(near([0])),
                suspended_at_least: fits(near([0])),
            },
        }
    }

    // Far samples measure rates past the drift limit; these reach the
    // allowance's margin and floor.
    fn exact(unslewed: u64) -> Taken {
        Taken {
            sample: Sample {
                offset: kani::any::<i8>().into(),
                bound: kani::any::<u8>().into(),
            },
            at: Moment {
                wall: unslewed,
                monotonic: unslewed,
                unslewed,
                uncertainty: 0,
                suspended_at_most: 0,
                suspended_at_least: 0,
            },
        }
    }

    fn of_matches_the_model(samples: &[Taken]) {
        let drift = Drift::of(samples.iter());
        assert_eq!(drift, drift_of(samples));
        // 500 ppm of actual time, per unit of unslewed time.
        let broken = drift.measured.is_some_and(|(low, high)| {
            i128::from(low) * 999_500 > 500 * 1_000_000_000
                || i128::from(high) * 1_000_500 < -500 * 1_000_000_000
        });
        assert_eq!(drift.breaks_limit(), broken);
        assert!(drift.allowance <= MAX_DRIFT_PPB);
    }

    macro_rules! of_harnesses {
        ($($name:ident: $samples:expr),*) => {$(
            #[kani::proof]
            #[kani::solver(kissat)]
            fn $name() {
                of_matches_the_model(&$samples);
            }
        )*};
    }

    of_harnesses!(
        of_one_sample: [far(64_000_000_000)],
        of_samples_at_one_moment: [far(64_000_000_000), far(64_000_000_000)],
        of_far_samples_a_nanosecond_apart: [far(0), far(1)],
        of_samples_a_poll_apart: [exact(0), exact(64_000_000_000)]
    );

    #[kani::proof]
    #[kani::solver(kissat)]
    fn grown_never_shrinks() {
        let drift = Drift {
            measured: None,
            allowance: if kani::any() {
                FLOOR_PPB
            } else {
                MAX_DRIFT_PPB
            },
            baseline: 32_000_000_000,
        };
        let elapsed: u64 = fits(near([0, 32_000_000_000, U64_MAX]));
        let later = elapsed.saturating_add(kani::any::<u8>().into());
        let at = |elapsed| drift.grown(Duration::from_nanos(elapsed));
        let grown_by = at(elapsed);
        assert_eq!(i128::from(grown_by), grown(drift, elapsed.into()));
        assert!(grown_by <= at(later));
    }

    #[kani::proof]
    fn a_floor_matches_the_model() {
        let before = Floor {
            earliest: Nanos(kani::any()),
            regressed: kani::any(),
        };
        let (earliest, latest): (u64, u64) = (kani::any(), kani::any());
        kani::assume(earliest <= latest);
        let raw = Reading {
            earliest: Nanos(earliest),
            latest: Nanos(latest),
        };
        let reached = if before.regressed { earliest } else { latest };
        let expected = if reached < before.earliest.0 {
            Err(ClockFault::Regressed {
                by: before.earliest.0 - earliest,
            })
        } else {
            Ok(Reading {
                earliest: Nanos(earliest.max(before.earliest.0)),
                latest: Nanos(latest),
            })
        };
        let mut floor = before;
        assert_eq!(floor.peek(raw), expected);
        assert_eq!(floor, before);
        assert_eq!(floor.hold(raw), expected);
        assert!(floor.earliest >= before.earliest);
        assert_eq!(floor.regressed, expected.is_err());
        if let Ok(reading) = expected {
            assert!(reading.earliest <= reading.latest);
            assert_eq!(floor.earliest, reading.earliest);
        }
    }

    fn end() -> i128 {
        near([
            i128::from(i64::MIN) - 3 * U64_MAX,
            0,
            U64_MAX,
            i128::from(i64::MAX) + 3 * U64_MAX,
        ])
    }

    #[kani::proof]
    #[kani::unwind(5)]
    fn meet_matches_the_model() {
        let ranges = [(end(), end()), (end(), end()), (end(), end())];
        let count: usize = kani::any();
        kani::assume(count <= ranges.len());
        let ranges = &ranges[..count];
        let low = ranges.iter().map(|range| range.0).max();
        let high = ranges.iter().map(|range| range.1).min();
        let model = low.zip(high).filter(|(low, high)| low <= high);
        assert_eq!(meet(ranges.iter().copied()), model);
    }

    #[kani::proof]
    fn spanning_matches_the_model() {
        let max = i128::from(MAX_BOUND);
        let low = near([-U64_MAX, -2 * max, 0, U64_MAX - 2 * max, U64_MAX]);
        let high = low + near([0, 2 * max]);
        let clamp = |at: i128| fits::<u64>(at.clamp(0, U64_MAX));
        let model = ((high - low) / 2 <= max).then(|| (clamp(low), clamp(high)));
        let reading = spanning(low, high).ok();
        assert_eq!(
            reading.map(|reading| (reading.earliest.0, reading.latest.0)),
            model
        );
    }

    fn next(carry: Carry, size: u64, now: u64) -> Carry {
        if size == 0 {
            return carry;
        }
        Carry {
            steps: fits((i128::from(carry.steps) + i128::from(size)).min(U64_MAX)),
            since: carry.since.max(now),
        }
    }

    #[kani::proof]
    fn carry_matches_the_model() {
        let carry = Carry {
            steps: fits(near([0, U64_MAX])),
            since: fits(near([0, U64_MAX])),
        };
        let now = fits(near([0, U64_MAX]));
        let size = fits(near([0, U64_MAX]));
        assert_eq!(carry.next(size, now), next(carry, size, now));
    }

    #[kani::proof]
    fn until_past_matches_the_model() {
        let earliest: u64 = fits(near([0, U64_MAX]));
        let until: u64 = fits(near([0, i128::from(earliest), U64_MAX]));
        let model = ((i128::from(until) - i128::from(earliest)).max(0) + 1).min(U64_MAX);
        let sleep = until_past(Nanos(earliest), Nanos(until));
        assert_eq!(sleep, Duration::from_nanos(fits(model)));
    }

    #[kani::proof]
    fn reading_matches_the_model() {
        let at: u64 = fits(near([0, U64_MAX]));
        let bound: u64 = fits(near([0, i128::from(MAX_BOUND), U64_MAX]));
        let (at, bound) = (i128::from(at), i128::from(bound));
        let model = (bound <= i128::from(MAX_BOUND))
            .then(|| ((at - bound).max(0), (at + bound).min(U64_MAX)));
        let reading = reading(fits(at), fits(bound))
            .ok()
            .map(|reading| (i128::from(reading.earliest.0), i128::from(reading.latest.0)));
        assert_eq!(reading, model);
        assert!(reading.is_none_or(|(earliest, latest)| earliest <= latest));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        clock::span,
        time::host::{Source, scripted},
    };
    use proptest::prelude::*;

    type TestResult<T = ()> = Result<T, Box<dyn std::error::Error + Send + Sync>>;

    const MS: u64 = 1_000_000;

    fn sample(offset: i64, bound: u64) -> Sample {
        Sample { offset, bound }
    }

    #[test]
    fn earliest_holds_when_the_narrowest_sample_leaves_the_window() -> TestResult {
        let time = std::sync::Arc::new(crate::ManualTime::new(1_800_000_000 * SECOND));
        let sampled = Sampled::new(sample(0, MS), time.clone());
        for _ in 1..WINDOW {
            time.advance(Duration::from_secs(1));
            sampled.add(sample(0, 50 * MS))?;
        }
        time.advance(Duration::from_secs(1));
        let before = sampled.now()?;
        sampled.add(sample(0, 50 * MS))?;
        let after = sampled.now()?;
        assert!(after.earliest >= before.earliest, "{before:?} {after:?}");
        Ok(())
    }

    #[test]
    fn earliest_holds_when_a_resync_raises_the_drift_allowance() -> TestResult {
        let time = std::sync::Arc::new(crate::ManualTime::new(1_800_000_000 * SECOND));
        let sampled = Sampled::new(sample(0, MS), time.clone());
        time.advance(Duration::from_secs(1_000));
        sampled.add(sample(0, MS))?;
        time.advance(Duration::from_secs(1_000));
        let before = sampled.now()?;
        let allowed = sampled.drift().allowance;
        sampled.add(sample(-30 * MS as i64, 10 * MS))?;
        assert!(sampled.drift().allowance > allowed);
        let after = sampled.now()?;
        assert!(after.earliest >= before.earliest, "{before:?} {after:?}");
        Ok(())
    }

    #[test]
    fn a_floor_raises_earliest_up_to_latest_and_faults_past_it() {
        let mut floor = Floor::default();
        assert_eq!(floor.hold(span(10, 20)), Ok(span(10, 20)));
        assert_eq!(floor.hold(span(12, 30)), Ok(span(12, 30)));
        assert_eq!(floor.hold(span(5, 15)), Ok(span(12, 15)));
        assert_eq!(floor.hold(span(1, 12)), Ok(span(12, 12)));
        assert_eq!(
            floor.hold(span(1, 11)),
            Err(ClockFault::Regressed { by: 11 })
        );
    }

    #[test]
    fn a_faulted_floor_holds_until_the_raw_earliest_reaches_it() {
        let mut floor = Floor::default();
        assert_eq!(floor.hold(span(10, 20)), Ok(span(10, 20)));
        assert_eq!(floor.hold(span(1, 9)), Err(ClockFault::Regressed { by: 9 }));
        assert_eq!(
            floor.hold(span(9, 19)),
            Err(ClockFault::Regressed { by: 1 })
        );
        assert_eq!(floor.hold(span(10, 20)), Ok(span(10, 20)));
        assert_eq!(floor.hold(span(3, 30)), Ok(span(10, 30)));
    }

    #[test]
    fn a_peek_neither_raises_nor_latches_a_floor() {
        let mut floor = Floor::default();
        assert_eq!(floor.hold(span(10, 20)), Ok(span(10, 20)));
        let held = floor;
        assert_eq!(floor.peek(span(15, 25)), Ok(span(15, 25)));
        assert_eq!(floor.peek(span(1, 9)), Err(ClockFault::Regressed { by: 9 }));
        assert_eq!(floor, held);
        assert_eq!(floor.hold(span(5, 15)), Ok(span(10, 15)));
    }

    fn disagreeing_behind() -> TestResult<(
        std::sync::Arc<crate::ManualTime>,
        Sampled<std::sync::Arc<crate::ManualTime>>,
    )> {
        let time = std::sync::Arc::new(crate::ManualTime::new(5_000 * MS));
        let sampled = Sampled::new(sample(0, MS), time.clone());
        time.advance(Duration::from_secs(1));
        sampled.add(sample(0, MS))?;
        sampled.now()?;
        let behind = sample(-500 * MS as i64, MS);
        assert_eq!(sampled.add(behind), Err(ClockFault::Drifted));
        Ok((time, sampled))
    }

    fn regressed(reading: Result<Reading, ClockFault>) -> bool {
        matches!(reading, Err(ClockFault::Regressed { .. }))
    }

    #[test]
    fn a_window_restarted_behind_the_floor_faults_until_it_has_caught_up() -> TestResult {
        let (time, sampled) = disagreeing_behind()?;
        assert!(regressed(sampled.now()));
        time.advance(Duration::from_millis(499));
        assert!(regressed(sampled.now()));
        time.advance(Duration::from_millis(3));
        let now = sampled.now()?;
        assert!(now.earliest <= now.latest, "{now:?}");
        Ok(())
    }

    #[test]
    fn a_windows_peek_leaves_its_floor_alone() -> TestResult {
        let (time, sampled) = disagreeing_behind()?;
        let floor = sampled.state.lock().floor;
        assert!(regressed(sampled.peek()));
        time.advance(Duration::from_millis(499));
        assert!(sampled.peek().is_ok());
        time.advance(Duration::from_secs(1));
        assert!(sampled.peek().is_ok());
        assert_eq!(sampled.state.lock().floor, floor);
        Ok(())
    }

    struct Stalling {
        time: crate::ManualTime,
        reads_left: std::sync::atomic::AtomicUsize,
        stalled: std::sync::mpsc::Sender<()>,
        resume: Mutex<std::sync::mpsc::Receiver<()>>,
    }

    impl TimeSource for Stalling {
        fn awake(&self) -> u64 {
            0
        }

        fn wall(&self) -> u64 {
            self.time.wall()
        }

        fn monotonic(&self) -> u64 {
            use std::sync::atomic::Ordering::SeqCst;
            let read = self.time.monotonic();
            let left = self
                .reads_left
                .try_update(SeqCst, SeqCst, |left| left.checked_sub(1));
            // The second read of a moment ends it, so the moment is sampled.
            if left == Ok(1) && self.stalled.send(()).is_ok() {
                let _ = self.resume.lock().recv();
            }
            read
        }

        fn unslewed(&self) -> u64 {
            self.time.unslewed()
        }
    }

    #[test]
    fn a_reading_takes_its_moment_under_the_lock() -> TestResult {
        let (stalled, stalls) = std::sync::mpsc::channel();
        let (resume, resumed) = std::sync::mpsc::channel();
        let time = std::sync::Arc::new(Stalling {
            time: crate::ManualTime::new(5_000 * MS),
            reads_left: 0.into(),
            stalled,
            resume: Mutex::new(resumed),
        });
        let sampled = Sampled::new(sample(0, MS), time.clone());
        time.reads_left
            .store(2, std::sync::atomic::Ordering::SeqCst);
        let locked = std::thread::scope(|scope| {
            let reader = scope.spawn(|| sampled.now());
            stalls.recv_timeout(Duration::from_secs(5))?;
            let locked = sampled.state.try_lock().is_none();
            resume.send(())?;
            reader.join().map_err(|_| "the reader panicked")??;
            TestResult::Ok(locked)
        })?;
        assert!(locked);
        Ok(())
    }

    #[test]
    fn a_step_is_held_whole_from_the_latest_step() {
        let carry = Carry::default().next(8 * MS, 10);
        assert_eq!((carry.steps(), carry.since()), (8 * MS, 10));
        assert_eq!(carry.next(0, 1_000 * MS), carry);
        let more = carry.next(2 * MS, 48 * MS);
        assert_eq!((more.steps(), more.since()), (10 * MS, 48 * MS));
        assert_eq!(more.next(u64::MAX, 50 * MS).steps(), u64::MAX);
    }

    #[test]
    fn the_wall_clock_reads_the_system_clock() {
        let now = 1_791_417_600_000_000_700;
        let (wall, asked) = scripted(&[now], wall_nanos);
        assert_eq!((wall, asked), (now, vec![Source::System]));
    }

    #[test]
    fn a_system_clock_before_1970_reads_as_zero() {
        assert_eq!(since_epoch(UNIX_EPOCH - Duration::from_secs(1)), 0);
        assert_eq!(since_epoch(UNIX_EPOCH + Duration::from_nanos(700)), 700);
    }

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
            let reading = if script.len() > 1 {
                script.pop()
            } else {
                script.first().copied()
            };
            reading.unwrap_or(Err(ClockFault::Unsynchronized))
        }

        fn wait(&self, until: Nanos) -> impl Future<Output = Result<(), ClockFault>> + Send {
            wait(self, until)
        }
    }

    async fn waited(clock: &Scripted, until: u64) -> TestResult<Result<(), ClockFault>> {
        let wait = clock.wait(Nanos(until));
        Ok(tokio::time::timeout(Duration::from_secs(1), wait).await?)
    }

    #[tokio::test(start_paused = true)]
    async fn a_wait_sleeps_again_when_the_bound_grows_during_a_sleep() -> TestResult {
        let clock = Scripted::new(&[Ok((10, 20)), Ok((12, 30)), Ok((15, 40)), Ok((99, 99))]);
        assert_eq!(waited(&clock, 14).await?, Ok(()));
        assert_eq!(clock.left(), 1);
        assert_eq!(clock.now()?.earliest, Nanos(99));
        Ok(())
    }

    #[tokio::test(start_paused = true)]
    async fn a_wait_until_the_earliest_time_sleeps() -> TestResult {
        let clock = Scripted::new(&[Ok((14, 20)), Ok((15, 20)), Ok((0, 0))]);
        assert_eq!(waited(&clock, 14).await?, Ok(()));
        assert_eq!(clock.left(), 1);
        Ok(())
    }

    #[tokio::test(start_paused = true)]
    async fn a_wait_until_a_passed_time_reads_once() -> TestResult {
        let clock = Scripted::new(&[Ok((15, 20)), Ok((0, 0))]);
        assert_eq!(waited(&clock, 14).await?, Ok(()));
        assert_eq!(clock.left(), 1);
        Ok(())
    }

    #[tokio::test(start_paused = true)]
    async fn a_clock_that_recovers_doesnt_resolve_a_faulted_wait() -> TestResult {
        let clock = Scripted::new(&[Ok((10, 20)), Err(ClockFault::Drifted), Ok((15, 20))]);
        assert_eq!(waited(&clock, 14).await?, Err(ClockFault::Drifted));
        assert_eq!(clock.left(), 1);
        Ok(())
    }

    // Readings lie this close to `until`, so every sleep is short.
    fn read() -> impl Strategy<Value = Result<i64, ClockFault>> {
        prop_oneof![
            6 => (-4..=4i64).prop_map(Ok),
            1 => Just(Err(ClockFault::Drifted)),
            1 => Just(Err(ClockFault::Unsynchronized)),
        ]
    }

    proptest! {
        #[test]
        fn a_wait_resolves_as_the_model_does(
            until in prop_oneof![0..8u64, any::<u64>(), u64::MAX - 7..=u64::MAX],
            reads in proptest::collection::vec(read(), 1..8),
        ) {
            let readings: Vec<_> = reads
                .into_iter()
                .map(|read| read.map(|off| (until.saturating_add_signed(off), u64::MAX)))
                .collect();
            let model = readings
                .iter()
                .position(|read| read.map_or(true, |(earliest, _)| earliest > until));
            let clock = Scripted::new(&readings);
            let runtime = tokio::runtime::Builder::new_current_thread()
                .enable_time()
                .start_paused(true)
                .build()?;
            let outcome = runtime.block_on(waited(&clock, until));
            match model {
                Some(at) => {
                    let expected = readings.get(at).map(|read| read.map(drop));
                    prop_assert_eq!(outcome.ok(), expected);
                    prop_assert_eq!(clock.left(), (readings.len() - at - 1).max(1));
                }
                None => prop_assert!(outcome.is_err()),
            }
        }
    }

    fn taken(wall: u64, monotonic: u64, offset: i64, bound: u64) -> Taken {
        Taken {
            sample: sample(offset, bound),
            at: Moment {
                wall,
                monotonic,
                unslewed: monotonic,
                uncertainty: 0,
                suspended_at_most: 0,
                suspended_at_least: 0,
            },
        }
    }

    #[test]
    fn a_pairs_slop_counts_both_bounds_and_both_uncertainties() {
        let mut earlier = taken(7, 2, 500, 100);
        let mut later = taken(1_000_000_007, 1_000_000_002, 1_500, 200);
        earlier.at.uncertainty = 30;
        later.at.uncertainty = 70;
        assert_eq!(measure([earlier, later].iter()), Some((600, 1_400)));
    }

    #[test]
    fn the_window_measures_the_unslewed_clocks_rate() {
        let second = 1_000_000_000;
        let samples: VecDeque<_> = (0..3)
            .map(|n| taken(n * 100 * second, n * 100 * second, (n * MS) as i64, MS))
            .collect();
        let drift = Drift::of(samples.iter());
        assert_eq!(drift.measured, Some((0, 20_000)));
        assert_eq!(drift.allowance, 50_000);
    }

    #[test]
    fn the_rate_is_of_actual_time_against_the_unslewed_clock() {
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
        let close: VecDeque<_> = [taken(0, 0, 0, MS), taken(0, MS, 0, MS)].into();
        assert_eq!(Drift::of(close.iter()).allowance, MAX_DRIFT_PPB);
        let second = 1_000_000_000;
        let changed: VecDeque<_> = [
            taken(0, 0, 0, 0),
            taken(0, 100 * second, 0, 0),
            taken(0, 200 * second, (50 * MS) as i64, 0),
        ]
        .into();
        assert_eq!(Drift::of(changed.iter()), unmeasured);
        let same: VecDeque<_> = [taken(0, 5, 0, MS), taken(0, 5, 0, MS)].into();
        assert_eq!(Drift::of(same.iter()), unmeasured);
    }

    #[test]
    fn a_measured_rate_is_applied_only_over_the_span_it_measured() -> TestResult {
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
        let newest = samples.back().ok_or("no samples")?;
        let later = Moment {
            wall: newest.at.wall + 1_000 * second,
            monotonic: newest.at.monotonic + 1_000 * second,
            unslewed: newest.at.unslewed + 1_000 * second,
            ..taken(0, 0, 0, 0).at
        };
        let (low, high) = newest.range(later, drift)?;
        let grown = drift_at(Duration::from_secs(448), drift.allowance)
            + drift_at(Duration::from_secs(552), MAX_DRIFT_PPB);
        assert_eq!(high - low, 2 * i128::from(MS / 10 + grown));
        assert_eq!(
            drift.grown(Duration::from_secs(100)),
            drift_at(Duration::from_secs(100), drift.allowance)
        );
        assert_eq!(Drift::UNMEASURED.grown(Duration::from_secs(2)), 1_000_502);
        Ok(())
    }

    #[test]
    fn only_a_range_wholly_past_the_drift_limit_breaks_it() {
        let second = 1_000_000_000;
        // Exact samples 1 s apart measure `rate` ppb, give or take `bound`.
        let breaks = |rate: i64, bound: u64| {
            let first = taken(0, 0, 0, 0);
            let later = taken(second, second, rate, bound);
            Drift::of([first, later].iter()).breaks_limit()
        };
        assert!(!breaks(500_250, 0));
        assert!(breaks(500_251, 0));
        assert!(!breaks(500_251, 1));
        assert!(!breaks(-499_750, 0));
        assert!(breaks(-499_751, 0));
        assert!(!breaks(-499_751, 1));
        assert!(!Drift::UNMEASURED.breaks_limit());
    }

    #[test]
    fn drift_at_a_rate_rounds_up() {
        assert_eq!(drift_at(Duration::from_secs(2), 50_000), 100_000);
        assert_eq!(drift_at(Duration::from_nanos(1), 1), 1);
        assert_eq!(drift_at(Duration::ZERO, MAX_DRIFT_PPB), 0);
        assert_eq!(drift_at(Duration::MAX, MAX_DRIFT_PPB), u64::MAX);
    }

    #[test]
    fn the_drift_rate_over_unslewed_time_is_500_ppm_of_actual_time_rounded_up() {
        assert_eq!(MAX_DRIFT_PPB, 500_251);
    }

    #[test]
    fn drift_grows_by_at_least_the_actual_time_a_slow_unslewed_clock_stands_for() {
        assert_eq!(drift(Duration::from_nanos(3_998_000)), 2_001);
        assert_eq!(drift(Duration::from_nanos(63_968_000_000)), 32_000_056);
        assert_eq!(drift(Duration::from_secs(2)), 1_000_502);
        assert_eq!(drift(Duration::from_nanos(1)), 1);
        assert_eq!(drift(Duration::ZERO), 0);
        assert_eq!(drift(Duration::MAX), u64::MAX);
    }

    #[test]
    fn the_jump_check_excuses_the_system_clocks_slew_at_500_ppm_each_way() {
        assert_eq!(excused(Duration::from_secs(2)), 2_000_000);
        assert_eq!(excused(Duration::from_nanos(3_999)), 2);
        assert_eq!(excused(Duration::from_nanos(4_000)), 4);
        assert_eq!(excused(Duration::MAX), u64::MAX);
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
    fn a_spanning_reading_clamps_to_u64() -> TestResult {
        let reading = spanning(-5, 7)?;
        assert_eq!((reading.earliest, reading.latest), (Nanos(0), Nanos(7)));
        let late = i128::from(u64::MAX);
        let reading = spanning(late - 3, late + 3)?;
        assert_eq!(
            (reading.earliest, reading.latest),
            (Nanos(u64::MAX - 3), Nanos(u64::MAX))
        );
        Ok(())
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
    fn a_sample_reads_off_the_unslewed_clock_and_widens_with_drift() {
        let at = |wall, monotonic, uncertainty| Moment {
            wall,
            monotonic,
            unslewed: monotonic,
            uncertainty,
            ..taken(0, 0, 0, 0).at
        };
        let taken = Taken {
            sample: sample(100, 7),
            at: at(1_000, 500, 2),
        };
        assert_eq!(
            taken.range(at(11_000, 10_500, 3), Drift::UNMEASURED),
            Ok((11_082, 11_118))
        );
        assert_eq!(
            taken.range(at(1_011_000, 10_500, 3), Drift::UNMEASURED),
            Ok((11_082 - 1_000_000, 11_118 + 1_000_000))
        );
        assert_eq!(
            taken.range(at(1_000 + 11 * MS, 500, 0), Drift::UNMEASURED),
            Err(ClockFault::Jumped { by: 11_000_000 })
        );
        assert_eq!(
            taken.range(at(1_000, 0, 0), Drift::UNMEASURED),
            Ok((1_091, 1_109))
        );
    }

    #[test]
    fn a_sample_ages_unslewed_and_the_jump_check_follows_the_slewed_clock() -> TestResult {
        let second = 1_000_000_000;
        let first = taken(0, 0, 0, MS);
        let later = Moment {
            wall: 2 * second - 100 * MS,
            monotonic: 2 * second - 100 * MS,
            unslewed: 2 * second,
            ..taken(0, 0, 0, 0).at
        };
        let (low, high) = first.range(later, Drift::UNMEASURED)?;
        let grown = i128::from(MS + drift_at(Duration::from_secs(2), MAX_DRIFT_PPB));
        let actual = i128::from(2 * second);
        assert_eq!((low, high), (actual - grown, actual + grown));
        let stepped = Moment {
            monotonic: 2 * second,
            ..later
        };
        assert_eq!(
            first.range(stepped, Drift::UNMEASURED),
            Err(ClockFault::Jumped {
                by: -100 * MS as i64
            })
        );
        Ok(())
    }

    // A6's known limitation.
    #[test]
    fn a_step_back_over_a_pause_can_hide_it_behind_the_unslewed_clocks_drift() -> TestResult {
        let second = 1_000_000_000;
        let first = taken(0, 0, 0, 0);
        let (counted, unslewed) = (1_000 * second, 1_000 * second - second / 2);
        let (pause, step_back) = (5 * MS, 5 * MS);
        let later = Moment {
            wall: counted + pause - step_back,
            monotonic: counted,
            unslewed,
            ..taken(0, 0, 0, 0).at
        };
        let (_, high) = first.range(later, Drift::UNMEASURED)?;
        let actual = i128::from(counted + pause);
        assert_eq!(actual - high, 4_999_125);
        Ok(())
    }

    #[test]
    fn a_system_clock_slewed_against_the_monotonic_one_isnt_a_jump() -> TestResult {
        let first = taken(0, 0, 0, 0);
        let after = |wall| Moment {
            wall,
            monotonic: 100 * 1_000 * MS,
            unslewed: 100 * 1_000 * MS,
            ..first.at
        };
        let slewed = 100 * 1_000 * MS + 40 * MS;
        let drifted = i128::from(drift(Duration::from_secs(100)));
        let (low, high) = first.range(after(slewed), Drift::UNMEASURED)?;
        assert_eq!(high - low, 2 * (drifted + i128::from(40 * MS)));
        let past = 100 * 1_000 * MS + 110 * MS + 1;
        assert!(matches!(
            first.range(after(past), Drift::UNMEASURED),
            Err(ClockFault::Jumped { .. })
        ));
        Ok(())
    }

    #[test]
    fn ranges_meet_where_they_all_overlap() {
        assert_eq!(meet([(0, 10), (5, 15), (-3, 8)]), Some((5, 8)));
        assert_eq!(meet([(0, 5), (5, 9)]), Some((5, 5)));
        assert_eq!(meet([(0, 4), (5, 9)]), None);
        assert_eq!(meet([]), None);
    }

    #[test]
    fn a_window_reads_where_its_samples_meet() -> TestResult {
        let wall = 5_000 * MS;
        let sampled = Sampled::new(sample(0, 10 * MS), crate::ManualTime::new(wall));
        assert_eq!(sampled.now()?, span(wall - 10 * MS, wall + 10 * MS));
        sampled.add(sample(5 * MS as i64, 10 * MS))?;
        assert_eq!(sampled.now()?, span(wall - 5 * MS, wall + 10 * MS));
        Ok(())
    }

    struct Leaping {
        time: std::sync::Arc<crate::ManualTime>,
        sampled: Sampled<std::sync::Arc<crate::ManualTime>>,
    }

    impl Leaping {
        fn before(leap: LeapSecond) -> Self {
            let time = std::sync::Arc::new(crate::ManualTime::new(5_000 * MS));
            let first = Taken {
                sample: sample(0, MS),
                at: time.moment(),
            };
            let sampled = Sampled::taking(first, Some(leap), time.clone());
            Self { time, sampled }
        }

        fn take_after(
            &self,
            millis: u64,
            offset: i64,
            bound: u64,
            announced: Option<LeapSecond>,
        ) -> Result<(), ClockFault> {
            self.time.advance(Duration::from_millis(millis));
            let fresh = Taken {
                sample: sample(offset * MS as i64, bound * MS),
                at: self.time.moment(),
            };
            self.sampled.take(fresh, announced)
        }

        fn holds(&self, millis: u64) -> TestResult<bool> {
            let now = self.sampled.now()?;
            Ok((now.earliest.0..=now.latest.0).contains(&(millis * MS)))
        }

        fn unsynchronized(&self) -> bool {
            self.sampled.now() == Err(ClockFault::Unsynchronized)
        }
    }

    const INSERT: &[Leap] = &[Leap::Insert];
    const DELETE: &[Leap] = &[Leap::Delete];
    const EITHER: &[Leap] = &[Leap::Insert, Leap::Delete];

    fn leap(month_end: u64, kinds: &[Leap]) -> TestResult<LeapSecond> {
        Ok(LeapSecond::of_kinds(month_end, kinds).ok_or("a leap")?)
    }

    #[test]
    fn a_window_wont_read_once_actual_time_may_be_past_a_leap_second() -> TestResult {
        let leaping = Leaping::before(leap(6_001 * MS + 1, INSERT)?);
        assert!(leaping.sampled.now().is_ok());
        let leaping = Leaping::before(leap(6_001 * MS, INSERT)?);
        assert!(leaping.unsynchronized());
        for millis in [0, 1, 1] {
            leaping.take_after(millis, 0, 1, None)?;
            assert!(leaping.unsynchronized());
        }
        leaping.take_after(1_000, 0, 1, None)?;
        assert!(leaping.sampled.now().is_ok());
        Ok(())
    }

    #[test]
    fn no_reading_before_an_inserted_leap_reaches_the_second_unix_time_repeats() -> TestResult {
        let leaping = Leaping::before(leap(7_000 * MS, INSERT)?);
        leaping.time.advance(Duration::from_millis(998));
        assert!(leaping.sampled.now()?.latest < Nanos(6_000 * MS));
        leaping.time.advance(Duration::from_millis(1));
        assert!(leaping.unsynchronized());
        Ok(())
    }

    #[test]
    fn a_sync_in_an_inserted_leaps_repeated_second_replaces_the_window() -> TestResult {
        let leaping = Leaping::before(leap(6_000 * MS, INSERT)?);
        leaping.take_after(1_500, -1_000, 1, None)?;
        assert!(leaping.holds(5_500)?);
        Ok(())
    }

    #[test]
    fn a_sync_after_a_deleted_leap_replaces_the_window() -> TestResult {
        let leaping = Leaping::before(leap(7_000 * MS, DELETE)?);
        leaping.take_after(1_500, 1_000, 1, None)?;
        assert!(leaping.holds(7_500)?);
        Ok(())
    }

    #[test]
    fn a_leap_excuses_only_the_second_it_moves_unix_time() -> TestResult {
        let drifted = Err(ClockFault::Drifted);
        let leaping = Leaping::before(leap(6_000 * MS, INSERT)?);
        assert_eq!(leaping.take_after(3_000, -30_000, 1, None), drifted);
        let leaping = Leaping::before(leap(6_000 * MS, INSERT)?);
        assert_eq!(leaping.take_after(800, 900, 400, None), drifted);
        let leaping = Leaping::before(leap(7_000 * MS, DELETE)?);
        assert_eq!(leaping.take_after(1_500, -1_000, 1, None), drifted);
        let leaping = Leaping::before(leap(60_000 * MS, INSERT)?);
        assert_eq!(leaping.take_after(1_000, -1_000, 1, None), drifted);
        Ok(())
    }

    #[test]
    fn a_sync_that_cannot_tell_keeps_the_leap_and_only_itself() -> TestResult {
        let leaping = Leaping::before(leap(6_000 * MS, INSERT)?);
        leaping.take_after(1_500, -500, 600, None)?;
        assert!(leaping.unsynchronized());
        leaping.take_after(0, -1_000, 1, None)?;
        assert!(leaping.unsynchronized());
        leaping.take_after(600, -1_000, 1, None)?;
        assert!(leaping.holds(6_100)?);
        Ok(())
    }

    #[test]
    fn a_sync_certainly_past_a_leap_that_never_came_keeps_the_window() -> TestResult {
        let leaping = Leaping::before(leap(6_000 * MS, INSERT)?);
        leaping.take_after(1_500, 0, 1, None)?;
        assert!(leaping.sampled.now().is_ok());
        assert_eq!(leaping.sampled.state.lock().window.older.len(), 1);
        Ok(())
    }

    fn floor_after(
        kinds: &[Leap],
        month_end: u64,
        step: i64,
        offset: i64,
        bound: u64,
    ) -> TestResult<(Floor, Floor)> {
        let leaping = Leaping::before(leap(month_end * MS, kinds)?);
        let mut held = Floor::default();
        held.hold(Reading {
            earliest: Nanos(4_000 * MS),
            latest: Nanos(4_000 * MS),
        })?;
        leaping.sampled.state.lock().floor = held;
        leaping.time.step(step * MS as i64);
        leaping.take_after(1_500, offset, bound, None)?;
        let floor = leaping.sampled.state.lock().floor;
        Ok((held, floor))
    }

    #[test]
    fn only_a_sync_that_moves_back_past_an_inserted_leap_resets_the_floor() -> TestResult {
        for (month_end, step, offset) in [(6_000, 0, -1_000), (5_400, -1_000, 0)] {
            let (_, floor) = floor_after(INSERT, month_end, step, offset, 1)?;
            assert_eq!(floor, Floor::default(), "{month_end} {step} {offset}");
        }
        for (kinds, month_end, offset, bound) in [
            (INSERT, 6_000, -500, 600),
            (INSERT, 6_000, 0, 1),
            (DELETE, 7_000, 1_000, 1),
        ] {
            let (held, floor) = floor_after(kinds, month_end, 0, offset, bound)?;
            assert_eq!(floor, held, "{kinds:?} {offset} {bound}");
        }
        Ok(())
    }

    #[test]
    fn a_leap_announced_in_its_last_second_doesnt_leave_the_floor_ahead() -> TestResult {
        let time = std::sync::Arc::new(crate::ManualTime::new(5_000 * MS));
        let sampled = Sampled::new(sample(0, MS), time.clone());
        let leaping = Leaping { time, sampled };
        leaping.time.advance(Duration::from_millis(900));
        assert!(leaping.holds(5_900)?);
        leaping.take_after(0, 0, 1, Some(leap(6_000 * MS, INSERT)?))?;
        assert!(leaping.unsynchronized());
        leaping.take_after(200, -1_000, 1, None)?;
        assert!(leaping.holds(5_100)?);
        Ok(())
    }

    #[test]
    fn leaps_join_their_kinds_within_a_month() -> TestResult {
        let either = leap(7_000 * MS, EITHER)?;
        assert_eq!(either.last_second(), Nanos(6_000 * MS));
        assert!(!either.passed_by(Nanos(7_000 * MS - 1)));
        assert!(either.passed_by(Nanos(7_000 * MS)));
        assert_eq!(LeapSecond::of_kinds(7_000 * MS, &[]), None);
        let inserted = leap(7_000 * MS, INSERT)?;
        let deleted = leap(7_000 * MS, DELETE)?;
        assert_eq!(deleted.joined(inserted), either);
        assert_eq!(deleted.joined(deleted), deleted);
        let later = leap(9_000 * MS, INSERT)?;
        assert_eq!(later.joined(inserted), later);
        Ok(())
    }

    #[test]
    fn conflicting_announcements_clear_only_once_past_either_way() -> TestResult {
        let either = leap(7_000 * MS, EITHER)?;
        let leaping = Leaping::before(either);
        leaping.time.advance(Duration::from_millis(1_000));
        assert!(leaping.unsynchronized());
        leaping.take_after(500, 1_000, 1, None)?;
        assert!(leaping.holds(7_500)?);
        let leaping = Leaping::before(either);
        leaping.take_after(2_500, -1_000, 1, None)?;
        assert!(leaping.holds(6_500)?);
        Ok(())
    }

    #[test]
    fn a_sync_announcing_the_other_kind_joins_the_pending_leap() -> TestResult {
        let leaping = Leaping::before(leap(7_000 * MS, INSERT)?);
        leaping.take_after(0, 0, 1, Some(leap(7_000 * MS, DELETE)?))?;
        leaping.take_after(1_500, 0, 1, None)?;
        assert!(leaping.unsynchronized());
        Ok(())
    }

    #[test]
    fn a_passed_leap_still_announced_is_not_noted_again() -> TestResult {
        let inserted = leap(6_000 * MS, INSERT)?;
        let leaping = Leaping::before(inserted);
        leaping.take_after(1_500, -1_000, 1, Some(inserted))?;
        leaping.take_after(200, -1_000, 1, Some(inserted))?;
        leaping.time.advance(Duration::from_millis(1_000));
        assert!(leaping.sampled.now().is_ok());
        leaping.take_after(0, -1_000, 1, Some(leap(9_000 * MS, INSERT)?))?;
        leaping.time.advance(Duration::from_millis(2_500));
        assert!(leaping.unsynchronized());
        Ok(())
    }

    #[test]
    fn a_sample_that_disagrees_resets_the_window() -> TestResult {
        let time = std::sync::Arc::new(crate::ManualTime::new(5_000 * MS));
        let sampled = Sampled::new(sample(0, MS), time.clone());
        time.advance(Duration::from_secs(1));
        sampled.add(sample(0, MS))?;
        time.advance(Duration::from_secs(1));
        assert_eq!(
            sampled.add(sample(1_000 * MS as i64, MS)),
            Err(ClockFault::Drifted)
        );
        let now = sampled.now()?;
        assert!(
            now.earliest.0.abs_diff(time.wall() + 1_000 * MS) <= MS,
            "{now:?}"
        );
        assert!(now.width() < 3 * MS);
        Ok(())
    }

    // One older sample can't tell a clock outside A5 from a wrong sample, so
    // the pair stays until a later one leaves them no rate in common.
    #[test]
    fn a_second_sample_that_disagrees_faults_until_the_next() -> TestResult {
        let time = std::sync::Arc::new(crate::ManualTime::new(5_000 * MS));
        let sampled = Sampled::new(sample(0, MS), time.clone());
        let ahead = sample(1_000 * MS as i64, MS);
        time.advance(Duration::from_secs(1));
        assert_eq!(sampled.add(ahead), Err(ClockFault::Drifted));
        assert_eq!(sampled.now(), Err(ClockFault::Drifted));
        time.advance(Duration::from_secs(1));
        assert_eq!(sampled.add(ahead), Err(ClockFault::Drifted));
        assert!(sampled.now().is_ok());
        Ok(())
    }

    #[test]
    fn a_window_holds_the_last_eight_samples() -> TestResult {
        let wall = 5_000 * MS;
        let sampled = Sampled::new(sample(0, MS), crate::ManualTime::new(wall));
        for _ in 0..7 {
            sampled.add(sample(0, 100 * MS))?;
        }
        assert_eq!(sampled.now()?, span(wall - MS, wall + MS));
        sampled.add(sample(0, 100 * MS))?;
        // The floor holds `earliest` where the dropped sample put it.
        assert_eq!(sampled.now()?, span(wall - MS, wall + 100 * MS));
        Ok(())
    }

    #[test]
    fn a_window_too_wide_is_unsynchronized() {
        let time = crate::ManualTime::new(5_000 * MS);
        let sampled = Sampled::new(sample(0, 2 * MAX_BOUND), time);
        assert_eq!(sampled.now(), Err(ClockFault::Unsynchronized));
    }
}

#[cfg(test)]
mod simulation {
    use std::{num::TryFromIntError, sync::Arc};

    use proptest::{collection::vec, prelude::*, test_runner::RngSeed};

    use super::*;
    use crate::ManualTime;

    type TestResult<T = ()> = Result<T, Box<dyn std::error::Error + Send + Sync>>;

    const MS: i64 = 1_000_000;

    fn config() -> ProptestConfig {
        ProptestConfig {
            rng_seed: RngSeed::Fixed(20_261_008),
            max_shrink_iters: 64,
            ..ProptestConfig::default()
        }
    }

    const START: i128 = 1_791_417_600_000_000_000;

    fn honest_drift(elapsed: u64) -> u64 {
        elapsed * MAX_DRIFT_PPM / 1_000_000
    }

    struct Node {
        time: Arc<ManualTime>,
        clock: Sampled<Arc<ManualTime>>,
        drift: f64,
    }

    impl Node {
        fn new(
            now: i128,
            offset: i64,
            bound: u64,
            error: f64,
            drift: f64,
        ) -> Result<Self, TryFromIntError> {
            let wall = u64::try_from(now - i128::from(offset))?;
            let time = Arc::new(ManualTime::new(wall));
            let clock = Sampled::new(sample(offset, bound, error), time.clone());
            Ok(Self { time, clock, drift })
        }

        fn pass(&self, by: u64) {
            let drift = (self.drift * honest_drift(by) as f64) as i64;
            self.time
                .advance(Duration::from_nanos(by.saturating_add_signed(drift)));
        }

        fn offset(&self, now: i128) -> Result<i64, TryFromIntError> {
            i64::try_from(now - i128::from(self.time.wall()))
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
        Pass(u64),
        Step(i64),
        Resync(f64, u64),
    }

    #[derive(Clone, Debug)]
    enum Lapse {
        Pass(u64),
        Pause(i64),
        Step(i64),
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

        #[test]
        fn a_reading_contains_actual_time(
            offset in -10_000 * MS..10_000 * MS,
            bound in 1_000u64..100_000_000,
            error in -1.0..1.0f64,
            drift in -1.0..1.0f64,
            events in events(),
        ) {
            let mut now = START;
            let node = Node::new(now, offset, bound, error, drift)?;
            let mut stepped = 0i64;
            let mut newest = (bound, node.time.unslewed());
            let mut highest = Nanos(0);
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
                        let fresh = sample(node.offset(now)?, bound, error);
                        prop_assert_eq!(node.clock.add(fresh), Ok(()));
                        stepped = 0;
                        newest = (bound, node.time.unslewed());
                    }
                }
                let elapsed = node.time.unslewed() - newest.1;
                let allowed = newest.0 + (elapsed * MAX_DRIFT_PPB).div_ceil(1_000_000_000) + 1 + stepped.unsigned_abs();
                let jumps = MAX_STEP + 2 * (elapsed * 500 / 1_000_000);
                match node.clock.now() {
                    Ok(reading) => {
                        prop_assert!(stepped.unsigned_abs() <= jumps);
                        let width = reading.width();
                        prop_assert!(width <= 2 * allowed, "{width} > 2 * {allowed}");
                        let (earliest, latest) = (reading.earliest.0, reading.latest.0);
                        prop_assert!(i128::from(earliest) <= now && now <= i128::from(latest));
                        prop_assert!(reading.earliest >= highest, "{reading:?} {highest:?}");
                        highest = reading.earliest;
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

        #[test]
        fn a_reading_contains_actual_time_across_pauses(
            offset in -10_000 * MS..10_000 * MS,
            bound in 1_000u64..100_000_000,
            error in -1.0..1.0f64,
            drift in prop_oneof![Just(-1.0), Just(1.0), -1.0..1.0f64],
            events in vec(prop_oneof![
                (0u64..10_000).prop_map(Lapse::Pass),
                (0..12 * MS).prop_map(Lapse::Pause),
                (-12 * MS..12 * MS).prop_map(Lapse::Step),
                (-1.0..1.0, 1_000u64..100_000_000).prop_map(|(e, b)| Lapse::Resync(e, b)),
            ], 1..30),
        ) {
            let mut now = START;
            let node = Node::new(now, offset, bound, error, drift)?;
            let paused = events.iter().any(|event| matches!(event, Lapse::Pause(_)));
            // A pause is actual time the clock didn't count, which can put
            // the measured range past the drift limit.
            let mut uncounted = false;
            let mut highest = Nanos(0);
            for event in events {
                match event {
                    Lapse::Pass(ms) => {
                        node.pass(ms * 1_000_000);
                        now += i128::from(ms) * 1_000_000;
                    }
                    Lapse::Pause(by) => {
                        uncounted |= by > 0;
                        node.time.step(by);
                        now += i128::from(by);
                    }
                    // A step back can hide a pause, past A6.
                    Lapse::Step(by) => node.time.step(if paused { by.abs() } else { by }),
                    Lapse::Resync(error, bound) => {
                        let fresh = sample(node.offset(now)?, bound, error);
                        let added = node.clock.add(fresh);
                        prop_assert!(added == Ok(()) || uncounted && added == Err(ClockFault::Drifted), "{added:?}");
                    }
                }
                match node.clock.now() {
                    Ok(reading) => {
                        let (earliest, latest) = (reading.earliest.0, reading.latest.0);
                        prop_assert!(i128::from(earliest) <= now && now <= i128::from(latest));
                        prop_assert!(reading.earliest >= highest, "{reading:?} {highest:?}");
                        highest = reading.earliest;
                    }
                    Err(ClockFault::Jumped { .. } | ClockFault::Unsynchronized) => {}
                    Err(ClockFault::Drifted) => prop_assert!(uncounted),
                    Err(other @ ClockFault::Regressed { .. }) => prop_assert!(false, "{other:?}"),
                }
            }
        }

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
            let nodes = nodes
                .into_iter()
                .map(|(offset, bound, error, drift)| Node::new(now, offset, bound, error, drift))
                .collect::<Result<Vec<_>, _>>()?;
            let mut events: Vec<(&Node, Nanos, i128, Option<i128>)> = Vec::new();
            let settle = |now: i128, events: &mut Vec<(&Node, Nanos, i128, Option<i128>)>| {
                for (node, stamp, _, ended) in events.iter_mut() {
                    if ended.is_none() && node.clock.now()?.earliest > *stamp {
                        *ended = Some(now);
                    }
                }
                Ok::<_, ClockFault>(())
            };
            for event in history.into_iter().map(Some).chain(std::iter::repeat_n(None, 200)) {
                match event {
                    Some(Some(pick)) => {
                        let node = nodes
                            .get(pick % nodes.len())
                            .ok_or_else(|| TestCaseError::fail("no such node"))?;
                        let stamp = node.clock.now()?.latest;
                        events.push((node, stamp, now, None));
                    }
                    Some(None) | None => {
                        for node in &nodes {
                            node.pass(1_000_000);
                        }
                        now += 1_000_000;
                    }
                }
                settle(now, &mut events)?;
            }
            for (_, earlier, _, ended) in &events {
                let ended = ended.ok_or_else(|| TestCaseError::fail("every event ends"))?;
                for (_, later, started, _) in &events {
                    if *started >= ended {
                        prop_assert!(later > earlier, "{later:?} started after {earlier:?}");
                    }
                }
            }
        }
    }

    struct Wandering {
        time: Arc<ManualTime>,
        clock: Sampled<Arc<ManualTime>>,
        rate: i64,
        now: i128,
    }

    impl Wandering {
        fn new(rate: i64) -> Result<Self, TryFromIntError> {
            let now = START;
            let time = Arc::new(ManualTime::new(u64::try_from(now)?));
            let clock = Sampled::new(
                Sample {
                    offset: 0,
                    bound: MS as u64,
                },
                time.clone(),
            );
            Ok(Self {
                time,
                clock,
                rate,
                now,
            })
        }

        fn pass(&mut self, by: u64) -> Result<(), TryFromIntError> {
            self.pass_slewed(by, 0)
        }

        fn pass_slewed(&mut self, by: u64, ppm: i64) -> Result<(), TryFromIntError> {
            let unslewed = i128::from(by) + i128::from(by) * i128::from(self.rate) / 1_000_000_000;
            let counted = unslewed * i128::from(1_000_000 + ppm) / 1_000_000;
            self.time.advance_slewed(
                Duration::from_nanos(u64::try_from(unslewed)?),
                Duration::from_nanos(u64::try_from(counted)?),
            );
            self.now += i128::from(by);
            Ok(())
        }

        fn offset(&self) -> Result<i64, TryFromIntError> {
            i64::try_from(self.now - i128::from(self.time.wall()))
        }

        fn resync(&self, offset: i64, error: f64) -> Result<(), ClockFault> {
            self.clock.add(sample(offset, MS as u64, error))
        }

        fn contains_actual_time(&self) -> Result<bool, ClockFault> {
            let reading = self.clock.now()?;
            let (earliest, latest) = (i128::from(reading.earliest.0), i128::from(reading.latest.0));
            Ok(earliest <= self.now && self.now <= latest)
        }
    }

    proptest! {
        #![proptest_config(config())]

        #[test]
        fn a_reading_contains_actual_time_while_the_rate_wanders(
            rate in -400_000i64..400_000,
            steps in vec((-1.0..1.0f64, -1.0..1.0f64, 0u32..6), 10..40),
        ) {
            let mut node = Wandering::new(rate)?;
            let poll = 64 * 1_000_000_000u64;
            for (wander, error, outage) in steps {
                node.rate += (wander * 1_250.0) as i64;
                for _ in 0..=outage {
                    node.pass(poll / 2)?;
                    prop_assert!(node.contains_actual_time().unwrap_or(true));
                    node.pass(poll / 2)?;
                    prop_assert!(node.contains_actual_time().unwrap_or(true));
                }
                prop_assert_eq!(node.resync(node.offset()?, error), Ok(()));
                prop_assert_eq!(node.contains_actual_time(), Ok(true));
            }
        }

        // The kernel moves `CLOCK_BOOTTIME` and the system clock together by
        // up to 10% of tick, 500 ppm of frequency and 500 ppm of `adjtime`.
        #[test]
        fn a_reading_contains_actual_time_across_slews(
            // The unslewed clock's count over actual time, where A5 is ±500 ppm.
            rate in prop_oneof![Just(-500_000i64), Just(500_000), -500_000i64..=500_000],
            events in vec((
                1u64..600,
                prop_oneof![Just(-101_000i64), Just(101_000), -101_000i64..=101_000],
                proptest::option::of(-1.0..=1.0f64),
            ), 1..30),
        ) {
            let mut node = Wandering::new(rate)?;
            let mut since = 0;
            for (seconds, ppm, resync) in events {
                node.pass_slewed(seconds * 1_000_000_000, ppm)?;
                since += seconds;
                if let Some(error) = resync {
                    prop_assert_eq!(node.resync(node.offset()?, error), Ok(()));
                    since = 0;
                }
                match node.contains_actual_time() {
                    Ok(held) => prop_assert!(held),
                    // The drift limit alone passes a second after 1,000 s.
                    Err(ClockFault::Unsynchronized) => prop_assert!(since > 900),
                    Err(other) => prop_assert!(false, "{other:?}"),
                }
            }
        }

        // Whole seconds keep each rate exact in nanoseconds, as the proof's
        // steady rate is.
        #[test]
        fn the_measured_allowance_covers_a_steady_rate(
            rate in prop_oneof![Just(-499_750i64), Just(500_250), Just(0), -499_750i64..=500_250],
            wander in prop_oneof![Just(-20_000i64), Just(20_000), -20_000i64..=20_000],
            beyond in prop_oneof![Just(-499_750i64), Just(500_250)],
            samples in vec((1u64..=64, -1.0..1.0f64, prop_oneof![1u64..1_000, 1u64..100_000_000], 0u64..1_000), 1..=WINDOW),
            read in 0u64..1_000,
            later in 0u64..1_000,
        ) {
            const SECOND: i128 = 1_000_000_000;
            let mut unslewed = 0;
            let window: Vec<Taken> = samples
                .into_iter()
                .map(|(gap, error, bound, uncertainty)| {
                    unslewed += gap * 1_000_000_000;
                    let actual = START + i128::from(unslewed) * (SECOND + i128::from(rate)) / SECOND;
                    let wall = START - 5 * i128::from(MS) + i128::from(unslewed);
                    Ok(Taken {
                        sample: sample(i64::try_from(actual - wall)?, bound, error),
                        at: Moment {
                            wall: u64::try_from(wall)?,
                            monotonic: unslewed,
                            unslewed,
                            uncertainty,
                            suspended_at_most: 0,
                            suspended_at_least: 0,
                        },
                    })
                })
                .collect::<Result<_, TryFromIntError>>()?;
            let drift = Drift::of(window.iter());
            prop_assert!(drift.allowance <= MAX_DRIFT_PPB);
            if let Some((low, high)) = drift.measured {
                prop_assert!(low <= rate && rate <= high, "{low} {high}");
            }
            prop_assert!(!drift.breaks_limit(), "{drift:?}");
            let seconds = |of: u64| Duration::from_secs(of);
            let (read, later) = (read.min(later), read.max(later));
            prop_assert!(drift.grown(seconds(read)) <= drift.grown(seconds(later)));
            let within = (read * 1_000_000_000).min(drift.baseline);
            let past = read * 1_000_000_000 - within;
            let wandered = (rate + wander).clamp(-499_750, 500_250);
            let deviation = i128::from(within) * i128::from(wandered) / SECOND
                + i128::from(past) * i128::from(beyond) / SECOND;
            prop_assert!(deviation.unsigned_abs() <= u128::from(drift.grown(seconds(read))));
        }

        #[test]
        fn a_reading_at_either_end_of_the_range_contains_actual_time(
            actual in prop_oneof![
                Just(0u64),
                0..=SECOND / 2,
                u64::MAX - 3 * SECOND / 2..=u64::MAX - SECOND,
                Just(u64::MAX - SECOND),
            ],
            offset in prop_oneof![Just(0i64), -1_000 * SECOND as i64..=1_000 * SECOND as i64],
            bound in prop_oneof![Just(0u64), Just(MAX_BOUND / 2), 0..=MAX_BOUND / 2],
            errors in (-1.0..=1.0f64, -1.0..=1.0f64),
            gaps in (0..=SECOND / 2, 0..=SECOND / 2),
        ) {
            let highest = i128::from(u64::MAX - SECOND);
            let offset = i128::from(offset).clamp(i128::from(actual) - highest, i128::from(actual));
            let wall = u64::try_from(i128::from(actual) - offset)?;
            let offset = i64::try_from(offset)?;
            let time = Arc::new(ManualTime::new(wall));
            let clock = Sampled::new(sample(offset, bound, errors.0), time.clone());
            time.advance(Duration::from_nanos(gaps.0));
            prop_assert_eq!(clock.add(sample(offset, bound, errors.1)), Ok(()));
            time.advance(Duration::from_nanos(gaps.1));
            let reading = clock.now()?;
            let actual = actual + gaps.0 + gaps.1;
            prop_assert!(reading.earliest.0 <= actual && actual <= reading.latest.0, "{actual} not in {reading:?}");
        }

        #[test]
        fn a_carry_holds_every_step_from_the_latest(
            reads in vec(
                (
                    prop_oneof![4 => Just(0u64), 2 => 1u64..20_000_000, 1 => Just(u64::MAX)],
                    prop_oneof![Just(0u64), 0u64..200_000_000, Just(u64::MAX / 4)],
                ),
                1..40,
            ),
        ) {
            let mut carry = Carry::default();
            let (mut now, mut held, mut since) = (0u64, 0u64, 0u64);
            for (size, after) in reads {
                now = now.saturating_add(after);
                carry = carry.next(size, now);
                if size > 0 {
                    held = held.saturating_add(size);
                    since = now;
                }
                prop_assert_eq!((carry.steps(), carry.since()), (held, since));
            }
        }
    }

    #[test]
    fn a_rate_that_changes_past_the_floor_is_caught() -> TestResult {
        let mut node = Wandering::new(0)?;
        let poll = 64 * 1_000_000_000u64;
        for _ in 0..8 {
            node.pass(poll)?;
            node.resync(node.offset()?, 0.0)?;
        }
        assert!(node.clock.drift().allowance < MAX_DRIFT_PPB);
        node.rate = 300_000;
        node.pass(300 * 1_000_000_000)?;
        assert_eq!(node.contains_actual_time(), Ok(false));
        assert_eq!(node.resync(node.offset()?, 0.0), Err(ClockFault::Drifted));
        assert_eq!(node.clock.drift(), Drift::UNMEASURED);
        Ok(())
    }

    #[test]
    fn a_clock_measured_past_the_drift_limit_faults_until_it_is_back_within_it() -> TestResult {
        let poll = 64 * 1_000_000_000u64;
        for rate in [800_000, -800_000] {
            let mut node = Wandering::new(rate)?;
            node.pass(poll)?;
            let resynced = node.resync(node.offset()?, 0.0);
            assert_eq!(resynced, Err(ClockFault::Drifted));
            for _ in 0..10 {
                node.pass(poll)?;
                assert_eq!(node.contains_actual_time(), Err(ClockFault::Drifted));
                let resynced = node.resync(node.offset()?, 0.0);
                assert_eq!(resynced, Err(ClockFault::Drifted));
                assert_eq!(node.contains_actual_time(), Err(ClockFault::Drifted));
            }
            node.rate = 0;
            node.pass(poll)?;
            let resynced = node.resync(node.offset()?, 0.0);
            assert_eq!(resynced, Err(ClockFault::Drifted));
            assert_eq!(node.contains_actual_time(), Ok(true));
        }
        Ok(())
    }

    #[test]
    fn samples_that_still_overlap_fault_once_they_measure_past_the_limit() -> TestResult {
        let mut node = Wandering::new(800_000)?;
        for _ in 0..3 {
            node.pass(1_000_000_000)?;
            assert_eq!(node.resync(node.offset()?, 0.0), Ok(()));
        }
        node.pass(5 * 1_000_000_000)?;
        // A step widens the older samples enough to still meet the newest.
        node.time.step(5_000_000);
        assert_eq!(node.resync(node.offset()?, 0.0), Err(ClockFault::Drifted));
        assert_eq!(node.contains_actual_time(), Err(ClockFault::Drifted));
        Ok(())
    }

    #[test]
    fn a_node_outside_its_bound_can_stamp_an_earlier_time() -> TestResult {
        let now = START;
        let honest = Node::new(now, 0, MS as u64, 0.0, 0.0)?;
        let liar = Node::new(now, 50 * MS, MS as u64, -50.0, 0.0)?;
        let stamped = honest.clock.now()?;
        for _ in 0..10 {
            honest.pass(1_000_000);
            liar.pass(1_000_000);
        }
        assert!(honest.clock.now()?.earliest > stamped.latest);
        let later = liar.clock.now()?;
        assert!(later.latest < stamped.latest, "{later:?} {stamped:?}");
        Ok(())
    }
}
