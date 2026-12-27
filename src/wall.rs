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

const MAX_BOUND: u64 = 1_000_000_000;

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

    fn grown(&self, elapsed: Duration) -> u64 {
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

fn step(step: i128, slack: u64, excused: u64) -> Result<u64, ClockFault> {
    let size = step.unsigned_abs();
    if size > u128::from(MAX_STEP) + u128::from(slack) + u128::from(excused) {
        return Err(ClockFault::Jumped {
            by: clamp_i64(step),
        });
    }
    Ok(saturate(size).saturating_add(slack))
}

fn nanos(elapsed: Duration) -> i128 {
    i128::from(saturate(elapsed.as_nanos()))
}

pub(crate) fn widening(from: Moment, to: Moment) -> Result<u64, ClockFault> {
    // Both clocks count a suspend only as well as the kernel puts it, which no
    // drift allowance covers.
    if from.suspended_before(to) {
        return Err(ClockFault::Unsynchronized);
    }
    // Slewed as the system clock is, so a slew isn't taken for a jump.
    let counted = Duration::from_nanos(to.monotonic.saturating_sub(from.monotonic));
    let moved = i128::from(to.wall) - i128::from(from.wall);
    let slack = from.uncertainty.saturating_add(to.uncertainty);
    step(moved - nanos(counted), slack, excused(counted))
}

pub(crate) fn until_past(earliest: Nanos, until: Nanos) -> Duration {
    Duration::from_nanos(until.0.saturating_sub(earliest.0).saturating_add(1))
}

pub(crate) async fn wait(clock: &(impl Clock + Sync), reading: Reading) -> Result<(), ClockFault> {
    let until = reading.latest;
    loop {
        let earliest = clock.now()?.earliest;
        if earliest > until {
            return Ok(());
        }
        tokio::time::sleep(until_past(earliest, until)).await;
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
struct Floor {
    earliest: Nanos,
    regressed: bool,
}

impl Floor {
    fn peek(self, raw: Reading) -> Result<Reading, ClockFault> {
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

    fn hold(&mut self, raw: Reading) -> Result<Reading, ClockFault> {
        let held = self.peek(raw);
        self.regressed = held.is_err();
        if let Ok(reading) = held {
            self.earliest = reading.earliest;
        }
        held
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
        earliest.0 >= self.month_end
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

    fn unix_steps(self) -> impl Iterator<Item = i128> {
        let second = i128::from(SECOND);
        [
            (self.kinds != Kinds::Deleted).then_some(-second),
            (self.kinds != Kinds::Inserted).then_some(second),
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

    #[cfg(test)]
    pub(crate) fn spanned(&self) -> Reading {
        Reading {
            earliest: self.earliest(),
            latest: self.latest(),
        }
    }

    fn middle(&self) -> u64 {
        self.at.wall.saturating_add_signed(self.sample.offset)
    }

    fn range(&self, now: Moment, drifting: Drift) -> Result<(i128, i128), ClockFault> {
        let widen = widening(self.at, now)?;
        let elapsed = Duration::from_nanos(now.unslewed.saturating_sub(self.at.unslewed));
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

#[derive(Clone, Copy, Debug)]
pub(crate) struct Synced {
    pub(crate) taken: Taken,
    pub(crate) spanned: Reading,
    pub(crate) leap: Option<LeapSecond>,
}

#[derive(Debug)]
struct State {
    window: Window,
    floor: Floor,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Leaps {
    pending: Option<LeapSecond>,
    passed: Option<u64>,
}

impl Leaps {
    fn may_be_past(&self, latest: Nanos) -> bool {
        self.pending
            .is_some_and(|leap| latest >= leap.last_second())
    }

    // `spanned` is from the earliest actual time can have been as the sync
    // began to the latest it can have been as its sample was stored. Gives
    // the leap the sync cleared, or the leaps to keep as it takes no sample:
    // it may span a leap, or fall in its last second.
    fn judge(
        self,
        announced: Option<LeapSecond>,
        spanned: Reading,
    ) -> Result<(Self, Option<LeapSecond>), Self> {
        let cleared = self.pending.filter(|leap| leap.passed_by(spanned.earliest));
        let passed = cleared.map(|leap| leap.month_end).or(self.passed);
        let pending = [announced, self.pending.filter(|_| cleared.is_none())]
            .into_iter()
            .flatten()
            .reduce(LeapSecond::joined)
            .filter(|leap| passed != Some(leap.month_end));
        let leaps = Self { pending, passed };
        if leaps.may_be_past(spanned.latest) {
            // With no sample taken, a window from before the cleared leap has
            // only that leap to fault it.
            return Err(if cleared.is_some() { self } else { leaps });
        }
        Ok((leaps, cleared))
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
        let leaps = Leaps {
            pending: None,
            passed: None,
        };
        Self::holding(Taken { sample, at }, leaps, time)
    }

    pub(crate) fn taking(synced: Synced, time: T) -> Result<Self, ClockFault> {
        let leaps = Leaps {
            pending: None,
            passed: None,
        };
        let (leaps, _) = leaps
            .judge(synced.leap, synced.spanned)
            .map_err(|_| ClockFault::Unsynchronized)?;
        Ok(Self::holding(synced.taken, leaps, time))
    }

    fn holding(first: Taken, leaps: Leaps, time: T) -> Self {
        Self {
            time,
            state: Mutex::new(State {
                window: Window::of(VecDeque::new(), first, leaps),
                floor: Floor::default(),
            }),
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
        let taken = Taken { sample, at };
        self.take(Synced {
            taken,
            spanned: taken.spanned(),
            leap: None,
        })
    }

    pub(crate) fn take(&self, synced: Synced) -> Result<(), ClockFault> {
        let fresh = synced.taken;
        let mut state = self.state.lock();
        let (leaps, cleared) = match state.window.leaps.judge(synced.leap, synced.spanned) {
            Ok(judged) => judged,
            Err(kept) => {
                state.window.leaps = kept;
                return Err(ClockFault::Unsynchronized);
            }
        };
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
        let as_is = agrees_moved_by(0);
        let moved = cleared.is_some_and(|leap| leap.unix_steps().any(agrees_moved_by));
        if samples.len() == WINDOW {
            samples.pop_front();
        }
        let mut next = Window::of(samples, fresh, leaps);
        // Alone, the fresh sample would be unmeasured and read again.
        if moved || !as_is && !next.drift.breaks_limit() {
            next = Window::of(VecDeque::new(), fresh, leaps);
        }
        let broken = next.drift.breaks_limit();
        state.window = next;
        if !(as_is || moved) || broken {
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

// Written apart from the code, which Kani and the property tests hold to these.
#[cfg(any(test, kani))]
mod model {
    use super::*;

    pub(crate) const U64_MAX: i128 = u64::MAX as i128;
    pub(crate) const JUMP_LIMIT: i128 = MAX_STEP as i128;

    fn saturated(value: i128) -> u64 {
        u64::try_from(value).unwrap_or(u64::MAX)
    }

    fn drift_at(elapsed: i128, ppb: u64) -> i128 {
        ((elapsed * i128::from(ppb) + 999_999_999) / 1_000_000_000).min(U64_MAX)
    }

    pub(super) fn grown(drift: Drift, elapsed: i128) -> i128 {
        let baseline = i128::from(drift.baseline);
        let measured = drift_at(elapsed.min(baseline), drift.allowance);
        let beyond = drift_at((elapsed - baseline).max(0), MAX_DRIFT_PPB);
        (measured + beyond).min(U64_MAX)
    }

    pub(crate) fn widening(from: Moment, to: Moment) -> Result<i128, ClockFault> {
        if from.suspended_at_most < to.suspended_at_least
            || to.suspended_at_most < from.suspended_at_least
        {
            return Err(ClockFault::Unsynchronized);
        }
        let counted = (i128::from(to.monotonic) - i128::from(from.monotonic)).max(0);
        let jump = i128::from(to.wall) - i128::from(from.wall) - counted;
        let slack = (i128::from(from.uncertainty) + i128::from(to.uncertainty)).min(U64_MAX);
        let excused = (2 * (counted * 500 / 1_000_000).min(U64_MAX)).min(U64_MAX);
        if JUMP_LIMIT + slack + excused < jump.abs() {
            return Err(ClockFault::Jumped {
                by: clamp_i64(jump),
            });
        }
        Ok((jump.abs().min(U64_MAX) + slack).min(U64_MAX))
    }

    pub(super) fn meet(ranges: &[(i128, i128)]) -> Option<(i128, i128)> {
        let low = ranges.iter().map(|range| range.0).max();
        let high = ranges.iter().map(|range| range.1).min();
        low.zip(high).filter(|(low, high)| low <= high)
    }

    pub(super) fn spanning(low: i128, high: i128) -> Option<Reading> {
        let clamp = |at: i128| Nanos(saturated(at.max(0)));
        ((high - low) / 2 <= i128::from(MAX_BOUND)).then(|| Reading {
            earliest: clamp(low),
            latest: clamp(high),
        })
    }

    #[derive(Debug, Default)]
    pub(super) struct Floored {
        pub(super) earliest: Nanos,
        pub(super) regressed: bool,
    }

    // `Floor::hold` in proofs/BoundedClock/Floor.lean.
    pub(super) fn hold(floor: &mut Floored, raw: Reading) -> Result<Reading, ClockFault> {
        let reached = if floor.regressed {
            raw.earliest
        } else {
            raw.latest
        };
        floor.regressed = reached < floor.earliest;
        if floor.regressed {
            return Err(ClockFault::Regressed {
                by: floor.earliest.0.saturating_sub(raw.earliest.0),
            });
        }
        floor.earliest = raw.earliest.max(floor.earliest);
        Ok(Reading {
            earliest: floor.earliest,
            ..raw
        })
    }

    pub(super) fn range(
        taken: &Taken,
        now: Moment,
        drift: Drift,
    ) -> Result<(i128, i128), ClockFault> {
        let widen = widening(taken.at, now)?;
        let elapsed = (i128::from(now.unslewed) - i128::from(taken.at.unslewed)).max(0);
        let center = i128::from(taken.at.wall) + i128::from(taken.sample.offset) + elapsed;
        let bound = i128::from(taken.sample.bound) + grown(drift, elapsed) + widen;
        Ok((center - bound, center + bound))
    }

    // `reading` in proofs/BoundedClock/Now.lean.
    pub(super) fn read(
        samples: &[Taken],
        drift: Drift,
        pending: Option<LeapSecond>,
        now: Moment,
    ) -> Result<Reading, ClockFault> {
        let (newest, older) = samples.split_last().ok_or(ClockFault::Unsynchronized)?;
        let ours = range(newest, now, drift)?;
        if breaks(drift) {
            return Err(ClockFault::Drifted);
        }
        let mut ranges: Vec<_> = older
            .iter()
            .filter_map(|taken| range(taken, now, drift).ok())
            .collect();
        ranges.push(ours);
        let (low, high) = meet(&ranges).ok_or(ClockFault::Drifted)?;
        let reading = spanning(low, high).ok_or(ClockFault::Unsynchronized)?;
        if pending.is_some_and(|leap| reading.latest.0 >= leap.month_end - SECOND) {
            return Err(ClockFault::Unsynchronized);
        }
        Ok(reading)
    }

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

    pub(super) fn drift_of(samples: &[Taken]) -> Drift {
        let mut met: Option<(i128, i128)> = None;
        for (at, later) in samples.iter().enumerate() {
            for earlier in samples.iter().take(at) {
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
            allowance: saturated(allowance),
            baseline: saturated(baseline.max(0)),
        }
    }

    // `breaksLimit` in proofs/BoundedClock/Measured.lean.
    pub(super) fn breaks(drift: Drift) -> bool {
        drift.measured.is_some_and(|(low, high)| {
            i128::from(low) * 999_500 > 500 * 1_000_000_000
                || i128::from(high) * 1_000_500 < -500 * 1_000_000_000
        })
    }

    type Judged = (Option<LeapSecond>, Option<u64>, Option<LeapSecond>, bool);

    // `judge` in proofs/BoundedClock/Across.lean.
    pub(super) fn judge(
        before: (Option<LeapSecond>, Option<u64>),
        announced: Option<LeapSecond>,
        spanned: Reading,
    ) -> Judged {
        let (pending, passed) = before;
        let joined = |a: LeapSecond, b: LeapSecond| LeapSecond {
            month_end: a.month_end,
            kinds: if a.month_end != b.month_end || a.kinds == b.kinds {
                a.kinds
            } else {
                Kinds::Either
            },
        };
        let cleared = pending.filter(|leap| spanned.earliest.0 >= leap.month_end);
        let passed = cleared.map(|leap| leap.month_end).or(passed);
        let kept = pending.filter(|_| cleared.is_none());
        let pending = match (announced, kept) {
            (Some(announced), Some(kept)) => Some(joined(announced, kept)),
            (announced, kept) => announced.or(kept),
        }
        .filter(|leap| passed != Some(leap.month_end));
        let refused = pending.is_some_and(|leap| spanned.latest.0 >= leap.month_end - SECOND);
        match refused && cleared.is_some() {
            true => (before.0, before.1, cleared, refused),
            false => (pending, passed, cleared, refused),
        }
    }

    #[cfg(test)]
    #[derive(Debug)]
    pub(super) struct Held {
        pub(super) samples: Vec<Taken>,
        pub(super) leaps: (Option<LeapSecond>, Option<u64>),
    }

    // `take` in proofs/BoundedClock/Take.lean.
    #[cfg(test)]
    pub(super) fn take(window: &mut Held, synced: Synced) -> Result<(), ClockFault> {
        let (pending, passed, cleared, refused) = judge(window.leaps, synced.leap, synced.spanned);
        if refused {
            window.leaps = (pending, passed);
            return Err(ClockFault::Unsynchronized);
        }
        let fresh = synced.taken;
        let drift = drift_of(&window.samples);
        let ours = range(&fresh, fresh.at, drift)?;
        let mut samples = Vec::new();
        let mut earlier = Vec::new();
        for &taken in &window.samples {
            if let Ok(read) = range(&taken, fresh.at, drift) {
                samples.push(taken);
                earlier.push(read);
            }
        }
        let agrees = |step: i128| {
            let mut ranges: Vec<_> = earlier.iter().map(|&(l, h)| (l + step, h + step)).collect();
            ranges.push(ours);
            meet(&ranges).is_some()
        };
        let second = i128::from(SECOND);
        let as_is = agrees(0);
        let moved = cleared.is_some_and(|leap| {
            leap.kinds != Kinds::Deleted && agrees(-second)
                || leap.kinds != Kinds::Inserted && agrees(second)
        });
        if samples.len() == WINDOW {
            samples.remove(0);
        }
        samples.push(fresh);
        if moved || !as_is && !breaks(drift_of(&samples)) {
            samples = vec![fresh];
        }
        let broken = breaks(drift_of(&samples));
        *window = Held {
            samples,
            leaps: (pending, passed),
        };
        if !(as_is || moved) || broken {
            Err(ClockFault::Drifted)
        } else {
            Ok(())
        }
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

    use super::model::{self, Floored, breaks, drift_of, grown, hold, judge, range};
    pub(crate) use super::model::{JUMP_LIMIT, U64_MAX, widening};

    // A moment after `from`, its system clock near an edge of the jump limit.
    pub(crate) fn later(from: Moment, unslewed: u64, slewed: u64) -> Moment {
        let uncertainty: u64 = fits(near([0, U64_MAX]));
        let slack = (i128::from(from.uncertainty) + i128::from(uncertainty)).min(U64_MAX);
        let limit = JUMP_LIMIT + slack + i128::from(excused(Duration::from_nanos(slewed)));
        let unmoved = i128::from(from.wall) + i128::from(slewed);
        Moment {
            wall: fits(near([
                0,
                unmoved - limit,
                unmoved,
                unmoved + limit,
                U64_MAX,
            ])),
            monotonic: slewed,
            unslewed,
            uncertainty,
            suspended_at_most: fits(near([0])),
            suspended_at_least: fits(near([0])),
        }
    }

    fn matches_the_model(to: u64, slewed: u64, drift: Drift) {
        let taken = far(0);
        let now = later(taken.at, to, slewed);
        assert_eq!(taken.range(now, drift), range(&taken, now, drift));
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
        assert_eq!(drift.breaks_limit(), breaks(drift));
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
        let mut model = Floored {
            earliest: before.earliest,
            regressed: before.regressed,
        };
        let expected = hold(&mut model, raw);
        let mut floor = before;
        assert_eq!(floor.peek(raw), expected);
        assert_eq!(floor, before);
        assert_eq!(floor.hold(raw), expected);
        assert_eq!(floor.earliest, model.earliest);
        assert!(floor.earliest >= before.earliest);
        assert_eq!(floor.regressed, expected.is_err());
        if let Ok(reading) = expected {
            assert!(reading.earliest <= reading.latest);
            assert_eq!(floor.earliest, reading.earliest);
        }
    }

    // The drift is given, since measuring one from two free samples takes past
    // nine minutes.
    #[kani::proof]
    #[kani::unwind(5)]
    fn a_window_of_one_faults_as_the_model_does() {
        let newest = far(0);
        let drift = Drift {
            measured: kani::any::<bool>().then_some((FASTEST_PPB + 1, FASTEST_PPB + 1)),
            allowance: MAX_DRIFT_PPB,
            baseline: 0,
        };
        let pending = a_leap();
        let now = later(newest.at, 64_000_000_000, 64_000_000_000);
        let window = Window {
            older: VecDeque::new(),
            newest,
            drift,
            leaps: Leaps {
                pending,
                passed: None,
            },
        };
        let read = window.read(now);
        assert_eq!(read, model::read(&[newest], drift, pending, now));
        kani::cover!(read.is_ok());
        kani::cover!(matches!(read, Err(ClockFault::Unsynchronized)));
        kani::cover!(matches!(read, Err(ClockFault::Jumped { .. })));
        kani::cover!(matches!(read, Err(ClockFault::Drifted)));
    }

    // Two symbolic samples take past nine minutes; only their offsets' gap
    // is free here, for the fault of ranges that don't meet.
    #[kani::proof]
    #[kani::unwind(5)]
    fn a_window_whose_ranges_may_not_meet_faults_as_the_model_does() {
        let moment = Moment {
            wall: 0,
            monotonic: 0,
            unslewed: 0,
            uncertainty: 0,
            suspended_at_most: 0,
            suspended_at_least: 0,
        };
        let taken = |offset| Taken {
            sample: Sample { offset, bound: 1 },
            at: moment,
        };
        let older = taken(kani::any::<i8>().into());
        let window = Window {
            older: [older].into_iter().collect(),
            newest: taken(0),
            drift: Drift::UNMEASURED,
            leaps: Leaps {
                pending: None,
                passed: None,
            },
        };
        let samples = [older, taken(0)];
        let read = window.read(moment);
        assert_eq!(read, model::read(&samples, Drift::UNMEASURED, None, moment));
        kani::cover!(read.is_ok());
        kani::cover!(matches!(read, Err(ClockFault::Drifted)));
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
        assert_eq!(meet(ranges.iter().copied()), model::meet(ranges));
    }

    #[kani::proof]
    fn spanning_matches_the_model() {
        let max = i128::from(MAX_BOUND);
        let low = near([-U64_MAX, -2 * max, 0, U64_MAX - 2 * max, U64_MAX]);
        let high = low + near([0, 2 * max]);
        assert_eq!(spanning(low, high).ok(), model::spanning(low, high));
    }

    fn a_leap() -> Option<LeapSecond> {
        let month_end = if kani::any() { 10 } else { 11 } * SECOND;
        let kinds: &[Leap] = match kani::any::<u8>() % 4 {
            0 => &[],
            1 => &[Leap::Insert],
            2 => &[Leap::Delete],
            _ => &[Leap::Insert, Leap::Delete],
        };
        LeapSecond::of_kinds(month_end, kinds)
    }

    // `judge` in proofs/BoundedClock/Across.lean.
    #[kani::proof]
    #[kani::unwind(4)]
    #[kani::solver(kissat)]
    fn judge_matches_the_model() {
        let before = Leaps {
            pending: a_leap(),
            passed: kani::any::<bool>().then_some(10 * SECOND),
        };
        let announced = a_leap();
        let near_a_leap = || {
            let at = near([9, 10, 11].map(|at| at * i128::from(SECOND)));
            Nanos(fits(at))
        };
        let spanned = Reading {
            earliest: near_a_leap(),
            latest: near_a_leap(),
        };
        let (pending, passed, cleared, refused) =
            judge((before.pending, before.passed), announced, spanned);
        match before.judge(announced, spanned) {
            Ok((leaps, was_cleared)) => {
                assert!(!refused);
                assert_eq!(was_cleared, cleared);
                assert_eq!((leaps.pending, leaps.passed), (pending, passed));
            }
            Err(leaps) => {
                assert!(refused);
                assert_eq!((leaps.pending, leaps.passed), (pending, passed));
            }
        }
    }

    // `spanning_capped` and `peek_capped` in proofs/BoundedClock, G15.
    #[kani::proof]
    fn a_served_reading_is_capped() {
        let (low, high): (i128, i128) = (kani::any(), kani::any());
        // Far past any range of an `i64` offset and `u64` clocks and bounds.
        let limit = 1u128 << 126;
        kani::assume(low <= high && low.unsigned_abs() < limit && high.unsigned_abs() < limit);
        let cap = i128::from(MAX_BOUND);
        let spanned = spanning(low, high);
        assert_eq!(spanned.is_err(), (high - low) / 2 > cap);
        let mut floor = Floor {
            earliest: Nanos(kani::any()),
            regressed: kani::any(),
        };
        if let Ok(reading) = spanned.and_then(|raw| floor.hold(raw)) {
            assert!(reading.earliest <= reading.latest);
            assert!((reading.latest.0 - reading.earliest.0) / 2 <= MAX_BOUND);
        }
    }

    #[kani::proof]
    fn until_past_matches_the_model() {
        let earliest: u64 = fits(near([0, U64_MAX]));
        let until: u64 = fits(near([0, i128::from(earliest), U64_MAX]));
        let model = ((i128::from(until) - i128::from(earliest)).max(0) + 1).min(U64_MAX);
        let sleep = until_past(Nanos(earliest), Nanos(until));
        assert_eq!(sleep, Duration::from_nanos(fits(model)));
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
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::{Arc, OnceLock, Weak};

    type TestResult<T = ()> = Result<T, Box<dyn std::error::Error + Send + Sync>>;

    const MS: u64 = 1_000_000;

    fn sample(offset: i64, bound: u64) -> Sample {
        Sample { offset, bound }
    }

    fn holds(reading: Reading, actual: u64) -> bool {
        (reading.earliest.0..=reading.latest.0).contains(&actual)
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
        let given = sampled.state.lock().floor.earliest;
        time.advance(Duration::from_millis(3));
        let now = sampled.now()?;
        // The window restarted on a sample half a second behind.
        assert!(holds(now, time.wall() - 500 * MS), "{now:?}");
        assert!(now.earliest >= given, "{now:?} {given:?}");
        Ok(())
    }

    #[test]
    fn a_windows_peek_leaves_its_floor_alone() -> TestResult {
        let (time, sampled) = disagreeing_behind()?;
        let floor = sampled.state.lock().floor;
        assert!(regressed(sampled.peek()));
        time.advance(Duration::from_millis(499));
        assert!(holds(sampled.peek()?, time.wall() - 500 * MS));
        time.advance(Duration::from_secs(1));
        assert!(holds(sampled.peek()?, time.wall() - 500 * MS));
        assert_eq!(sampled.state.lock().floor, floor);
        Ok(())
    }

    #[derive(Default)]
    struct Probing {
        time: crate::ManualTime,
        sampled: OnceLock<Weak<Sampled<Arc<Probing>>>>,
        locked: Mutex<Vec<bool>>,
    }

    impl TimeSource for Probing {
        fn awake(&self) -> u64 {
            self.time.awake()
        }

        fn wall(&self) -> u64 {
            self.time.wall()
        }

        fn monotonic(&self) -> u64 {
            self.time.monotonic()
        }

        fn unslewed(&self) -> u64 {
            self.time.unslewed()
        }

        fn moment(&self) -> Moment {
            if let Some(sampled) = self.sampled.get().and_then(Weak::upgrade) {
                let locked = sampled.state.try_lock().is_none();
                self.locked.lock().push(locked);
            }
            self.time.moment()
        }
    }

    #[test]
    fn a_reading_takes_its_moment_under_the_lock() -> TestResult {
        let time = Arc::new(Probing::default());
        let sampled = Arc::new(Sampled::new(sample(0, MS), time.clone()));
        time.sampled
            .set(Arc::downgrade(&sampled))
            .map_err(|_| "set once")?;
        sampled.now()?;
        assert_eq!(*time.locked.lock(), [true]);
        Ok(())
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

    struct Scripted {
        script: Mutex<Vec<Result<Reading, ClockFault>>>,
        reads: AtomicUsize,
    }

    impl Scripted {
        fn new(readings: &[Result<(u64, u64), ClockFault>]) -> Self {
            let readings = readings.iter().rev().map(|reading| {
                reading.map(|(earliest, latest)| Reading {
                    earliest: Nanos(earliest),
                    latest: Nanos(latest),
                })
            });
            Self {
                script: Mutex::new(readings.collect()),
                reads: AtomicUsize::new(0),
            }
        }

        fn left(&self) -> usize {
            self.script.lock().len()
        }
    }

    impl Clock for Scripted {
        fn now(&self) -> Result<Reading, ClockFault> {
            // More than a second's sleeps: a wait that only spins gets a fault.
            if self.reads.fetch_add(1, Ordering::SeqCst) >= 10_000 {
                return Err(ClockFault::Unsynchronized);
            }
            let mut script = self.script.lock();
            let reading = if script.len() > 1 {
                script.pop()
            } else {
                script.first().copied()
            };
            reading.unwrap_or(Err(ClockFault::Unsynchronized))
        }

        fn wait(&self, reading: Reading) -> impl Future<Output = Result<(), ClockFault>> + Send {
            wait(self, reading)
        }
    }

    async fn waited(clock: &Scripted, until: u64) -> TestResult<Result<(), ClockFault>> {
        let wait = clock.wait(span(0, until));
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
    async fn a_wait_on_a_reading_ending_at_earliest_sleeps() -> TestResult {
        let clock = Scripted::new(&[Ok((14, 20)), Ok((15, 20)), Ok((0, 0))]);
        assert_eq!(waited(&clock, 14).await?, Ok(()));
        assert_eq!(clock.left(), 1);
        Ok(())
    }

    #[tokio::test(start_paused = true)]
    async fn a_wait_on_a_passed_reading_reads_once() -> TestResult {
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

    const START: u64 = 1_800_000_000 * SECOND;

    // Tokio's timer is rounded up to a millisecond.
    const SLACK: u64 = 2 * MS;

    struct Recorded<F> {
        read: F,
        given: Mutex<Vec<Reading>>,
    }

    impl<F: Fn() -> Result<Reading, ClockFault> + Send + Sync> Clock for Recorded<F> {
        fn now(&self) -> Result<Reading, ClockFault> {
            let reading = (self.read)()?;
            let mut given = self.given.lock();
            // A wait that never resolves ends in a fault.
            if given.len() >= 1_000 {
                return Err(ClockFault::Unsynchronized);
            }
            given.push(reading);
            Ok(reading)
        }

        fn wait(&self, reading: Reading) -> impl Future<Output = Result<(), ClockFault>> + Send {
            wait(self, reading)
        }
    }

    impl<F> Recorded<F> {
        fn new(read: F) -> Self {
            Self {
                read,
                given: Mutex::default(),
            }
        }

        fn in_time(&self, waited: Reading, actual: u64) -> Result<Option<u64>, String> {
            let given = self.given.lock();
            let slept = given.iter().rev().nth(1).map(|reading| reading.width());
            let latest = waited.latest.0;
            let late = slept.is_some_and(|width| actual > latest + width + SLACK);
            if actual <= latest || late {
                return Err(format!("{actual} {waited:?} {slept:?}"));
            }
            Ok(slept)
        }
    }

    async fn waits_out(first: Sample, older: &[Sample], resync: Sample) -> TestResult<(u64, u64)> {
        let time = std::sync::Arc::new(crate::ManualTime::new(START));
        let sampled = std::sync::Arc::new(Sampled::new(first, time.clone()));
        for &sample in older {
            sampled.add(sample)?;
        }
        let reading = sampled.now()?;
        let source = sampled.clone();
        let clock = std::sync::Arc::new(Recorded::new(move || source.now()));
        let waiting = clock.clone();
        let task = tokio::spawn(async move { waiting.wait(reading).await });
        tokio::task::yield_now().await;
        let ms = Duration::from_millis(1);
        let pass = async || {
            time.advance(ms);
            tokio::time::advance(ms).await;
            tokio::task::yield_now().await;
        };
        pass().await;
        sampled.add(resync)?;
        let began = tokio::time::Instant::now();
        while !task.is_finished() {
            assert!(began.elapsed() < Duration::from_secs(10), "never resolved");
            pass().await;
        }
        task.await??;
        let slept = clock.in_time(reading, time.wall())?;
        Ok((reading.width(), slept.ok_or("it never slept")?))
    }

    #[tokio::test(start_paused = true)]
    async fn a_wait_ends_in_time_when_a_sync_narrows_the_bound_during_a_sleep() -> TestResult {
        let wide = sample(-(SECOND as i64), SECOND);
        let (waited_on, slept) = waits_out(wide, &[], sample(0, 0)).await?;
        assert_eq!((waited_on, slept), (2 * SECOND, 2 * SECOND));
        Ok(())
    }

    #[tokio::test(start_paused = true)]
    async fn a_wait_ends_in_time_when_a_sync_widens_the_bound_during_a_sleep() -> TestResult {
        // The last resync drops the narrow sample from the window.
        let wide = sample(0, 50 * MS);
        let older = [wide; WINDOW - 1];
        let (waited_on, slept) = waits_out(sample(0, MS), &older, wide).await?;
        assert_eq!(waited_on, 2 * MS);
        assert!(slept > 50 * MS, "{slept}");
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

    fn drawn(
        errors: VecDeque<(u64, u64)>,
        actual: impl Fn() -> u64 + Send + Sync,
    ) -> impl Fn() -> Result<Reading, ClockFault> + Send + Sync {
        let errors = Mutex::new(errors);
        move || {
            let mut errors = errors.lock();
            let drawn = if errors.len() > 1 {
                errors.pop_front()
            } else {
                errors.front().copied()
            };
            let (before, after) = drawn.unwrap_or_default();
            let actual = actual();
            Ok(span(actual - before, actual + after))
        }
    }

    proptest! {
        #![proptest_config(crate::seeded())]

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

        #[test]
        fn a_wait_ends_within_the_width_it_last_slept_on(
            errors in proptest::collection::vec((0..50 * MS, 0..50 * MS), 1..8),
            late in 0..100 * MS,
        ) {
            let runtime = tokio::runtime::Builder::new_current_thread()
                .enable_time()
                .start_paused(true)
                .build()?;
            runtime.block_on(async {
                let began = tokio::time::Instant::now();
                let actual = move || START + saturate(began.elapsed().as_nanos());
                let clock = Recorded::new(drawn(errors.into_iter().collect(), actual));
                let reading = (clock.read)()?;
                tokio::time::advance(Duration::from_nanos(late)).await;
                let asked = actual();
                clock.wait(reading).await?;
                let slept = clock.in_time(reading, actual()).map_err(TestCaseError::fail)?;
                if slept.is_none() {
                    prop_assert_eq!(actual(), asked);
                }
                Ok(())
            })?;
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
    fn a_bound_past_a_second_is_unsynchronized() {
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
            let leaps = Leaps {
                pending: Some(leap),
                passed: None,
            };
            let sampled = Sampled::holding(first, leaps, time.clone());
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
            self.sampled.take(Synced {
                taken: fresh,
                spanned: fresh.spanned(),
                leap: announced,
            })
        }

        fn holds(&self, millis: u64) -> TestResult<bool> {
            Ok(holds(self.sampled.now()?, millis * MS))
        }

        fn unsynchronized(&self) -> bool {
            self.sampled.now() == Err(ClockFault::Unsynchronized)
        }
    }

    const INSERT: &[Leap] = &[Leap::Insert];
    const DELETE: &[Leap] = &[Leap::Delete];
    const EITHER: &[Leap] = &[Leap::Insert, Leap::Delete];
    const REFUSED: Result<(), ClockFault> = Err(ClockFault::Unsynchronized);

    fn leap(month_end: u64, kinds: &[Leap]) -> TestResult<LeapSecond> {
        Ok(LeapSecond::of_kinds(month_end, kinds).ok_or("a leap")?)
    }

    #[test]
    fn a_window_wont_read_once_actual_time_may_be_past_a_leap_second() -> TestResult {
        let leaping = Leaping::before(leap(6_001 * MS + 1, INSERT)?);
        assert!(leaping.holds(5_000)?);
        let leaping = Leaping::before(leap(6_001 * MS, INSERT)?);
        assert!(leaping.unsynchronized());
        for millis in [0, 1, 1] {
            assert_eq!(leaping.take_after(millis, 0, 1, None), REFUSED);
            assert!(leaping.unsynchronized());
        }
        leaping.take_after(1_000, 0, 1, None)?;
        assert!(leaping.holds(6_002)?);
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
    fn only_a_sync_past_an_inserted_leaps_repeated_second_replaces_the_window() -> TestResult {
        let leaping = Leaping::before(leap(6_000 * MS, INSERT)?);
        assert_eq!(leaping.take_after(1_500, -1_000, 1, None), REFUSED);
        assert!(leaping.unsynchronized());
        leaping.take_after(1_000, -1_000, 1, None)?;
        assert!(leaping.holds(6_500)?);
        assert_eq!(leaping.sampled.state.lock().window.older.len(), 0);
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
    fn a_sync_that_cannot_tell_keeps_the_leap_and_takes_nothing() -> TestResult {
        let leaping = Leaping::before(leap(6_000 * MS, INSERT)?);
        assert_eq!(leaping.take_after(1_500, -500, 600, None), REFUSED);
        assert!(leaping.unsynchronized());
        assert_eq!(leaping.take_after(0, -1_000, 1, None), REFUSED);
        assert!(leaping.unsynchronized());
        leaping.take_after(600, -1_000, 1, None)?;
        assert!(leaping.holds(6_100)?);
        Ok(())
    }

    #[test]
    fn a_sync_certainly_past_a_leap_that_never_came_keeps_the_window() -> TestResult {
        let leaping = Leaping::before(leap(6_000 * MS, INSERT)?);
        leaping.take_after(1_500, 0, 1, None)?;
        assert!(leaping.holds(6_500)?);
        assert_eq!(leaping.sampled.state.lock().window.older.len(), 1);
        Ok(())
    }

    fn floor_after(
        kinds: &[Leap],
        month_end: u64,
        step: i64,
        offset: i64,
        bound: u64,
    ) -> TestResult<(Result<(), ClockFault>, Floor, Floor)> {
        let leaping = Leaping::before(leap(month_end * MS, kinds)?);
        let mut held = Floor::default();
        held.hold(Reading {
            earliest: Nanos(4_000 * MS),
            latest: Nanos(4_000 * MS),
        })?;
        leaping.sampled.state.lock().floor = held;
        leaping.time.step(step * MS as i64);
        let stored = leaping.take_after(1_500, offset, bound, None);
        let floor = leaping.sampled.state.lock().floor;
        Ok((stored, held, floor))
    }

    #[test]
    fn no_sync_at_a_leap_resets_the_floor() -> TestResult {
        // A sync is refused while its latest may reach the leap's last second.
        for (kinds, month_end, step, offset, bound, expected) in [
            (INSERT, 6_000, 0, -1_000, 1, REFUSED),
            (INSERT, 5_400, -1_000, 0, 1, Ok(())),
            (INSERT, 6_000, 0, -500, 600, REFUSED),
            (INSERT, 6_000, 0, 0, 1, Ok(())),
            (DELETE, 7_000, 0, 1_000, 1, Ok(())),
        ] {
            let (stored, held, floor) = floor_after(kinds, month_end, step, offset, bound)?;
            assert_eq!(stored, expected, "{kinds:?} {month_end} {offset} {bound}");
            assert_eq!(floor, held, "{kinds:?} {month_end} {offset} {bound}");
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
        let inserted = leap(6_000 * MS, INSERT)?;
        assert_eq!(leaping.take_after(0, 0, 1, Some(inserted)), REFUSED);
        assert!(leaping.unsynchronized());
        assert_eq!(leaping.take_after(200, -1_000, 1, None), REFUSED);
        leaping.take_after(1_000, -1_000, 1, None)?;
        assert!(leaping.holds(6_100)?);
        Ok(())
    }

    // The leap cleared stays pending with the sample refused, since the window is
    // from before it.
    #[test]
    fn a_sync_that_may_span_a_leap_takes_nothing_even_as_it_clears_another() -> TestResult {
        let leaping = Leaping::before(leap(5_000 * MS, INSERT)?);
        let next = leap(7_000 * MS, INSERT)?;
        assert_eq!(leaping.take_after(1_500, 0, 1, Some(next)), REFUSED);
        assert!(leaping.unsynchronized());
        let leaps = leaping.sampled.state.lock().window.leaps;
        assert_eq!(leaps.pending, Some(leap(5_000 * MS, INSERT)?));
        assert_eq!(leaps.passed, None);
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
        assert_eq!(leaping.take_after(2_500, -1_000, 1, None), REFUSED);
        leaping.take_after(1_000, -1_000, 1, None)?;
        assert!(leaping.holds(7_500)?);
        Ok(())
    }

    #[test]
    fn a_sync_announcing_the_other_kind_joins_the_pending_leap() -> TestResult {
        let leaping = Leaping::before(leap(7_000 * MS, INSERT)?);
        leaping.take_after(0, 0, 1, Some(leap(7_000 * MS, DELETE)?))?;
        assert_eq!(leaping.take_after(1_500, 0, 1, None), REFUSED);
        assert!(leaping.unsynchronized());
        Ok(())
    }

    #[test]
    fn a_passed_leap_still_announced_is_not_noted_again() -> TestResult {
        let inserted = leap(6_000 * MS, INSERT)?;
        let leaping = Leaping::before(inserted);
        leaping.take_after(2_500, -1_000, 1, Some(inserted))?;
        leaping.take_after(200, -1_000, 1, Some(inserted))?;
        leaping.time.advance(Duration::from_millis(1_000));
        assert!(leaping.holds(7_700)?);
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
        let now = sampled.now()?;
        assert!(holds(now, time.wall() + 1_000 * MS), "{now:?}");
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

    proptest! {
        #![proptest_config(crate::seeded())]

        // G15 and E10.
        #[test]
        fn a_reading_is_ok_until_its_half_width_passes_the_cap(
            bound in MAX_BOUND - 3 * MS..=MAX_BOUND + 1,
            passed in 0..8 * SECOND,
            offset in -1_000_000_000_000i64..1_000_000_000_000,
        ) {
            let time = std::sync::Arc::new(crate::ManualTime::new(1_800_000_000 * SECOND));
            let sampled = Sampled::new(sample(offset, bound), time.clone());
            time.advance(Duration::from_nanos(passed));
            let grown = (u128::from(passed) * u128::from(MAX_DRIFT_PPB)).div_ceil(1_000_000_000);
            let half = u128::from(bound) + grown;
            match sampled.now() {
                Ok(reading) => {
                    prop_assert!(half <= u128::from(MAX_BOUND), "{reading:?}");
                    prop_assert_eq!(u128::from(reading.width()), 2 * half);
                }
                Err(fault) => {
                    prop_assert!(half > u128::from(MAX_BOUND), "{fault}");
                    prop_assert_eq!(fault, ClockFault::Unsynchronized);
                }
            }
        }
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

    use proptest::{collection::vec, prelude::*};

    use super::*;
    use crate::ManualTime;

    type TestResult<T = ()> = Result<T, Box<dyn std::error::Error + Send + Sync>>;

    const MS: i64 = 1_000_000;

    fn config() -> ProptestConfig {
        ProptestConfig {
            max_shrink_iters: 64,
            ..crate::seeded()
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

    struct Since {
        bound: u64,
        unslewed: u64,
        stepped: i64,
        highest: Nanos,
    }

    impl Since {
        fn new(bound: u64, node: &Node) -> Self {
            Self {
                bound,
                unslewed: node.time.unslewed(),
                stepped: 0,
                highest: Nanos(0),
            }
        }

        fn synced(&mut self, bound: u64, node: &Node) {
            *self = Self {
                highest: self.highest,
                ..Self::new(bound, node)
            };
        }

        fn elapsed(&self, node: &Node) -> u64 {
            node.time.unslewed() - self.unslewed
        }

        fn allowed(&self, node: &Node) -> u64 {
            let drift = (self.elapsed(node) * MAX_DRIFT_PPB).div_ceil(1_000_000_000);
            self.bound + drift + 1 + self.stepped.unsigned_abs()
        }

        fn judge(
            &mut self,
            node: &Node,
            read: Result<Reading, ClockFault>,
        ) -> Result<(), TestCaseError> {
            let stepped = self.stepped.unsigned_abs();
            let jumps = MAX_STEP + 2 * (self.elapsed(node) * 500 / 1_000_000);
            if let Err(ClockFault::Jumped { by }) = read {
                prop_assert!(stepped > jumps);
                prop_assert_eq!(by, self.stepped);
                return Ok(());
            }
            prop_assert!(stepped <= jumps, "{read:?}");
            match read {
                Ok(reading) => {
                    let highest = self.highest;
                    prop_assert!(reading.earliest >= highest, "{reading:?} {highest:?}");
                    self.highest = reading.earliest;
                }
                Err(ClockFault::Unsynchronized) => {
                    let allowed = self.allowed(node);
                    prop_assert!(allowed > MAX_BOUND, "{allowed} is within a second");
                }
                Err(_) => {}
            }
            Ok(())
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
            let mut since = Since::new(bound, &node);
            for event in events {
                match event {
                    Event::Pass(ms) => {
                        node.pass(ms * 1_000_000);
                        now += i128::from(ms) * 1_000_000;
                    }
                    Event::Step(by) => {
                        node.time.step(by);
                        since.stepped += by;
                    }
                    Event::Resync(error, bound) => {
                        let fresh = sample(node.offset(now)?, bound, error);
                        prop_assert_eq!(node.clock.add(fresh), Ok(()));
                        since.synced(bound, &node);
                    }
                }
                let read = node.clock.now();
                since.judge(&node, read)?;
                match read {
                    Ok(reading) => {
                        let (width, allowed) = (reading.width(), since.allowed(&node));
                        prop_assert!(width <= 2 * allowed, "{width} > 2 * {allowed}");
                        let (earliest, latest) = (reading.earliest.0, reading.latest.0);
                        prop_assert!(i128::from(earliest) <= now && now <= i128::from(latest));
                    }
                    Err(ClockFault::Jumped { .. } | ClockFault::Unsynchronized) => {}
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
            let mut since = Since::new(bound, &node);
            let mut taken = vec![(node.time.wall(), node.time.unslewed(), 0)];
            let mut pauses = 0;
            // The floor keeps an `earliest` given while the window spanned a
            // pause.
            let mut held = 0;
            let mut regressed = false;
            for event in events {
                match event {
                    Lapse::Pass(ms) => {
                        node.pass(ms * 1_000_000);
                        now += i128::from(ms) * 1_000_000;
                    }
                    Lapse::Pause(by) => {
                        uncounted |= by > 0;
                        pauses += by;
                        node.time.step(by);
                        since.stepped += by;
                        now += i128::from(by);
                    }
                    // A step back can hide a pause, past A6.
                    Lapse::Step(by) => {
                        let by = if paused { by.abs() } else { by };
                        node.time.step(by);
                        since.stepped += by;
                    }
                    Lapse::Resync(error, bound) => {
                        let fresh = sample(node.offset(now)?, bound, error);
                        let added = node.clock.add(fresh);
                        prop_assert!(added == Ok(()) || uncounted && added == Err(ClockFault::Drifted), "{added:?}");
                        since.synced(bound, &node);
                        taken.push((node.time.wall(), node.time.unslewed(), pauses));
                    }
                }
                let read = node.clock.now();
                since.judge(&node, read)?;
                let window = node
                    .clock
                    .state
                    .lock()
                    .window
                    .samples()
                    .map(|kept| {
                        let at = (kept.at.wall, kept.at.unslewed);
                        taken.iter().rfind(|sample| (sample.0, sample.1) == at).copied()
                    })
                    .collect::<Option<Vec<_>>>()
                    .ok_or_else(|| TestCaseError::fail("an unknown sample"))?;
                // A11 excludes a pause between two of the window's samples.
                // Then A5 alone limits the miss: the drift limit since the
                // oldest of them.
                let (_, oldest, before) = window.first().copied().unwrap_or_default();
                let unsteady = window.iter().any(|&(_, _, paused)| paused != before);
                let miss = if unsteady {
                    super::drift(Duration::from_nanos(node.time.unslewed() - oldest))
                } else {
                    0
                };
                match read {
                    Ok(reading) => {
                        let (earliest, latest) = (i128::from(reading.earliest.0), i128::from(reading.latest.0));
                        let highest = (now + i128::from(miss)).max(held);
                        prop_assert!(earliest <= highest && now - i128::from(miss) <= latest, "{now} not within {miss} of {reading:?}");
                        if unsteady {
                            held = held.max(earliest);
                        }
                        regressed = false;
                    }
                    Err(ClockFault::Jumped { .. } | ClockFault::Unsynchronized) => {}
                    Err(ClockFault::Drifted) => prop_assert!(uncounted),
                    // Only a floor ahead of what a reading can end at starts a
                    // regression.
                    Err(fault @ ClockFault::Regressed { .. }) => {
                        let floor = i128::from(since.highest.0);
                        prop_assert!(regressed || floor > now - i128::from(miss), "{fault}: {floor} {now} {miss}");
                        regressed = true;
                    }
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
                    prop_assert_eq!(node.contains_actual_time(), Ok(true));
                    node.pass(poll / 2)?;
                    prop_assert_eq!(node.contains_actual_time(), Ok(true));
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

#[cfg(test)]
mod histories {
    use std::{sync::Arc, time::Duration};

    use proptest::{collection::vec, prelude::*};

    use super::model::{Floored, Held, drift_of, hold, read, take};
    use super::*;
    use crate::ManualTime;

    const MS: i64 = 1_000_000;
    const START: u64 = 1_791_417_600_000_000_000;

    fn config() -> ProptestConfig {
        ProptestConfig {
            cases: 2_000,
            max_shrink_iters: 256,
            ..crate::seeded()
        }
    }

    #[derive(Clone, Debug)]
    enum Event {
        Pass(u64),
        Pause(i64),
        Suspend(u64),
        Sync {
            error: i64,
            bound: u64,
            width: u64,
            announced: Option<Vec<Leap>>,
        },
        Read,
    }

    fn kinds() -> impl Strategy<Value = Option<Vec<Leap>>> {
        proptest::option::weighted(
            0.4,
            proptest::sample::subsequence(vec![Leap::Insert, Leap::Delete], 1..=2),
        )
    }

    fn events() -> impl Strategy<Value = Vec<Event>> {
        let sync = || {
            let error = prop_oneof![
                6 => -MS..MS,
                1 => -2_000 * MS..2_000 * MS,
            ];
            let bound = prop_oneof![4 => 1..20 * MS, 1 => 600 * MS..2_000 * MS];
            let width = prop_oneof![0..10 * MS, 0..3_000 * MS];
            (error, bound, width, kinds()).prop_map(|(error, bound, width, announced)| {
                Event::Sync {
                    error,
                    bound: bound.cast_unsigned(),
                    width: width.cast_unsigned(),
                    announced,
                }
            })
        };
        let event = prop_oneof![
            3 => (0..3_000 * MS).prop_map(|by| Event::Pass(by.cast_unsigned())),
            1 => (0..100_000 * MS).prop_map(|by| Event::Pass(by.cast_unsigned())),
            1 => (-12 * MS..12 * MS).prop_map(Event::Pause),
            1 => (0..2 * SECOND).prop_map(Event::Suspend),
            6 => sync(),
            5 => Just(Event::Read),
        ];
        vec(event, 1..60)
    }

    // `now` in proofs/BoundedClock/Fault.lean.
    fn answer(window: &Held, floor: &mut Floored, now: Moment) -> Result<Reading, ClockFault> {
        let drift = drift_of(&window.samples);
        let raw = read(&window.samples, drift, window.leaps.0, now)?;
        hold(floor, raw)
    }

    // Kani runs out of memory on `take`, so this stands in for a harness.
    #[test]
    fn take_on_small_windows_goes_as_the_model_does()
    -> Result<(), Box<dyn std::error::Error + Send + Sync>> {
        const OFFSETS: [i64; 3] = [0, 1_000 * MS, -1_000 * MS];
        const BOUNDS: [u64; 2] = [1, 600_000_000];
        const KINDS: [&[Leap]; 4] = [
            &[],
            &[Leap::Insert],
            &[Leap::Delete],
            &[Leap::Insert, Leap::Delete],
        ];
        let polled = |poll: u64, choice: usize| {
            let at = (poll + 1) * 1_000 * SECOND;
            Taken {
                sample: Sample {
                    offset: OFFSETS.iter().copied().cycle().nth(choice).unwrap_or(0),
                    bound: BOUNDS.iter().copied().cycle().nth(choice / 3).unwrap_or(1),
                },
                at: Moment {
                    wall: at,
                    monotonic: at,
                    unslewed: at,
                    uncertainty: 0,
                    suspended_at_most: 0,
                    suspended_at_least: 0,
                },
            }
        };
        let leaps: Vec<_> = [10, 11]
            .into_iter()
            .flat_map(|month_end| {
                KINDS.map(|kinds| LeapSecond::of_kinds(month_end * SECOND, kinds))
            })
            .collect();
        let windows = (0..6)
            .map(|a| vec![polled(0, a)])
            .chain((0..36).map(|both| vec![polled(0, both % 6), polled(1, both / 6)]));
        for samples in windows {
            for fresh in 0..6 {
                // The last is an invalid moment, which can't be read even
                // against itself.
                for (at_most, at_least) in [(0, 0), (1, 1), (0, 1)] {
                    for spanned in [9, 11] {
                        for (&pending, &announced) in
                            leaps.iter().flat_map(|p| leaps.iter().map(move |a| (p, a)))
                        {
                            let mut fresh = polled(2, fresh);
                            fresh.at.suspended_at_most = at_most;
                            fresh.at.suspended_at_least = at_least;
                            let synced = Synced {
                                taken: fresh,
                                spanned: Reading {
                                    earliest: Nanos(spanned * SECOND),
                                    latest: Nanos(spanned * SECOND),
                                },
                                leap: announced,
                            };
                            let mut older: VecDeque<Taken> = samples.iter().copied().collect();
                            let newest = older.pop_back().ok_or("a sample")?;
                            let leaps = Leaps {
                                pending,
                                passed: None,
                            };
                            let sampled = Sampled {
                                time: Arc::new(ManualTime::new(START)),
                                state: Mutex::new(State {
                                    window: Window::of(older, newest, leaps),
                                    floor: Floor::default(),
                                }),
                            };
                            let mut model = Held {
                                samples: samples.clone(),
                                leaps: (pending, None),
                            };
                            assert_eq!(sampled.take(synced), take(&mut model, synced));
                            agree(&sampled, &model);
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn agree(sampled: &Sampled<Arc<ManualTime>>, model: &Held) {
        let state = sampled.state.lock();
        let kept: Vec<_> = state.window.samples().map(|t| (t.sample, t.at)).collect();
        let expected: Vec<_> = model.samples.iter().map(|t| (t.sample, t.at)).collect();
        assert_eq!(kept, expected);
        let leaps = (state.window.leaps.pending, state.window.leaps.passed);
        assert_eq!(leaps, model.leaps);
        assert_eq!(state.window.drift, drift_of(&model.samples));
    }

    proptest! {
        #![proptest_config(config())]

        #[test]
        fn a_history_of_syncs_and_readings_goes_as_the_model_does(
            events in events(),
            before in 2 * SECOND..200 * SECOND,
            inserted in any::<bool>(),
        ) {
            let time = Arc::new(ManualTime::new(START));
            let month_end = START + before;
            let step = if inserted { -1_000 * MS } else { 1_000 * MS };
            let mut unleapt = START;
            let actual = |unleapt: u64| {
                let leaps_at = if inserted { month_end } else { month_end - SECOND };
                if unleapt < leaps_at {
                    unleapt
                } else {
                    unleapt.wrapping_add_signed(step)
                }
            };
            let taken = |at: Moment, offset: i64, bound: u64| Taken {
                sample: Sample { offset, bound },
                at,
            };
            let first = taken(time.moment(), 0, MS.cast_unsigned());
            let synced = Synced {
                taken: first,
                spanned: first.spanned(),
                leap: None,
            };
            let sampled = Sampled::taking(synced, time.clone())
                .map_err(|fault| TestCaseError::fail(fault.to_string()))?;
            let mut model = Held {
                samples: vec![first],
                leaps: (None, None),
            };
            let mut floor = Floored::default();
            for event in events {
                match event {
                    Event::Pass(by) => {
                        time.advance(Duration::from_nanos(by));
                        unleapt += by;
                    }
                    Event::Pause(by) => {
                        time.step(by);
                        unleapt = unleapt.saturating_add_signed(by.max(0));
                    }
                    Event::Suspend(by) => {
                        time.suspend(Duration::from_nanos(by));
                        unleapt += by;
                    }
                    Event::Sync { error, bound, width, announced } => {
                        let at = time.moment();
                        let now = actual(unleapt);
                        let offset = now.cast_signed() - at.wall.cast_signed() + error;
                        let synced = Synced {
                            taken: taken(at, offset, bound),
                            spanned: Reading {
                                earliest: Nanos(now.saturating_sub(width)),
                                latest: Nanos(now.saturating_add(width)),
                            },
                            leap: announced.and_then(|kinds| {
                                LeapSecond::of_kinds(month_end, &kinds)
                            }),
                        };
                        prop_assert_eq!(sampled.take(synced), take(&mut model, synced));
                    }
                    Event::Read => {
                        let now = time.moment();
                        let reading = sampled.now();
                        prop_assert!(reading.map_or(true, |r| r.width() / 2 <= MAX_BOUND));
                        prop_assert_eq!(reading, answer(&model, &mut floor, now));
                    }
                }
                agree(&sampled, &model);
            }
        }
    }
}
