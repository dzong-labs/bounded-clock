use std::{future::Future, time::Duration};

use parking_lot::Mutex;

use crate::{Clock, ClockFault, Nanos, Reading};
use libc::{c_int, c_long};

use crate::{
    ClockError, ClockStatus, Moment, OsTime, TimeSource,
    chrony::{Address, Chrony, Report, Update},
    crosscheck::{Peeked, Primary},
    status::Faults,
    wall::{self, Carry, Floor, MAX_BOUND, SECOND},
};

const PHASE_LIMIT_MICROS: u64 = 16_000_000;

// chrony reports sample ages and spans in whole seconds, and dates a sample
// taken before a step back by the stepped clock, so it looks younger.
const SLACK_SECONDS: u64 = 2;

// chrony resets an NTP source it replaces only after eight unanswered polls,
// so none is combined and then reset between reads this close together.
// A refresher reads a second after its last read ends, so two reads together
// must take under about a second.
const READ_GAP: u64 = 2 * SECOND;

#[derive(Debug)]
pub struct LinuxClock<T = OsTime> {
    time: T,
    state: Mutex<State>,
    // Held across a whole read of chrony, so an older report can't settle
    // after a newer one.
    refreshing: Mutex<()>,
    chrony: Chrony,
    faults: Faults,
    kernel: fn() -> Kernel,
}

const SLEWED_TOGETHER: u64 = 0;

// Each replacement of the reference carries, so the jitter of a clock read
// mustn't cause one.
const SHARPER_BY: u64 = 10_000;

// Against a wide reference, the first sharp reading would replace it and carry.
const REFERENCE_MOMENTS: usize = 8;

type Kernel = (c_int, c_int, c_long);

// chrony slews only through the kernel's tick, held within 10% of nominal, and
// its frequency, held within 500 ppm, so the system clock gains or loses less
// than an eighth of the monotonic time on actual time. `maxerror` alone doesn't cover that: chrony
// can write a new one and start slewing as soon as it has been read.
const SLEW_DIVISOR: u64 = 8;

#[derive(Clone, Copy)]
pub(crate) struct Sampled {
    before: u64,
    kernel: Kernel,
}

impl Sampled {
    fn slewed(self, now: Moment) -> u64 {
        let latest = now.monotonic.saturating_add(now.uncertainty.div_ceil(2));
        latest.saturating_sub(self.before).div_ceil(SLEW_DIVISOR)
    }
}

#[derive(Clone, Copy)]
struct Advanced {
    step: Result<(), ClockFault>,
    widening: u64,
    carried: u64,
}

impl Advanced {
    fn reading(self, sampled: Sampled, now: Moment) -> Result<Reading, ClockFault> {
        self.step?;
        self.widened(sampled, now)
    }

    fn widened(self, sampled: Sampled, now: Moment) -> Result<Reading, ClockFault> {
        let widening = self.widening.saturating_add(sampled.slewed(now));
        raw(sampled.kernel, widening, now.wall)
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Reference {
    moment: Moment,
    carry: Carry,
}

impl Reference {
    fn next(self, now: Moment) -> (Self, Advanced) {
        let moved = i128::from(now.wall) - i128::from(self.moment.wall);
        let elapsed = Duration::from_nanos(now.monotonic.saturating_sub(self.moment.monotonic));
        // A moment reads the system clock within half its uncertainty of the
        // middle.
        let fuzz = self
            .moment
            .uncertainty
            .div_ceil(2)
            .saturating_add(now.uncertainty.div_ceil(2));
        let divergence = moved - wall::nanos(elapsed);
        let size = divergence.unsigned_abs();
        let reach = wall::saturate(size).saturating_add(fuzz);
        let sharper =
            self.moment.uncertainty > now.uncertainty.saturating_mul(2).saturating_add(SHARPER_BY);
        // Against a new reference, what hid against the old one is carried.
        let (moment, carry) = if sharper || size > u128::from(fuzz) {
            (now, self.carry.next(reach, now.monotonic))
        } else {
            (self.moment, self.carry)
        };
        let advanced = Advanced {
            step: wall::step(divergence, fuzz, SLEWED_TOGETHER).map(drop),
            widening: self.carry.steps().saturating_add(reach),
            carried: carry.steps(),
        };
        (Self { moment, carry }, advanced)
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
struct Watch {
    since: u64,
    read: u64,
    update: Update,
    sources: Vec<Address>,
}

#[derive(Debug)]
struct State {
    reference: Reference,
    watch: Option<Watch>,
    unreachable_since: Option<u64>,
    floor: Floor,
}

impl State {
    fn new(moment: Moment) -> Self {
        Self {
            reference: Reference {
                moment,
                carry: Carry::default(),
            },
            watch: None,
            unreachable_since: None,
            floor: Floor::default(),
        }
    }

    fn read(&mut self, sampled: Sampled, now: Moment) -> Result<Reading, ClockFault> {
        let raw = self.advance(now).reading(sampled, now)?;
        self.floor.hold(raw)
    }

    fn advance(&mut self, now: Moment) -> Advanced {
        let (next, advanced) = self.reference.next(now);
        self.reference = next;
        advanced
    }

    // `now.wall` was read within its uncertainty of the instant `over` is
    // about.
    fn widen(&mut self, sampled: Sampled, over: Reading, now: Moment) {
        let (state, _, maxerror) = sampled.kernel;
        let margin = bound(state, maxerror)
            .saturating_add(sampled.slewed(now))
            .saturating_add(now.uncertainty);
        let carry = self.reference.carry;
        self.reference.carry = carry.covering(over, now.wall, margin, now.monotonic);
    }
}

fn settle(
    carry: Carry,
    watch: Option<Watch>,
    report: &Report,
    started: u64,
    ended: u64,
) -> (Carry, Option<Watch>) {
    if carry.steps() == 0 {
        return (carry, None);
    }
    let age = started.saturating_sub(carry.since()) / SECOND;
    let slack = SLACK_SECONDS.saturating_add(carry.steps().div_ceil(SECOND));
    let postdated = report.synced
        && report
            .sources
            .iter()
            .all(|source| source.oldest.saturating_add(slack) < age);
    if !postdated {
        return (carry, None);
    }
    let kept = watch.filter(|watch| {
        watch.since == carry.since()
            && ended.saturating_sub(watch.read) <= READ_GAP
            && report
                .sources
                .iter()
                .all(|source| watch.sources.contains(&source.address))
    });
    match kept {
        Some(watch) if watch.update == report.update => (
            carry,
            Some(Watch {
                read: started,
                ..watch
            }),
        ),
        Some(_) => (Carry::default(), None),
        None => {
            let watch = Watch {
                since: carry.since(),
                read: started,
                update: report.update,
                sources: report.sources.iter().map(|source| source.address).collect(),
            };
            (carry, Some(watch))
        }
    }
}

impl LinuxClock {
    pub fn prime() -> Result<Self, ClockError> {
        Self::prime_with(OsTime)
    }
}

impl<T: TimeSource> LinuxClock<T> {
    pub fn prime_with(time: T) -> Result<Self, ClockError> {
        Self::prime_from(time, Chrony::local(), read)
    }

    fn prime_from(time: T, chrony: Chrony, kernel: fn() -> Kernel) -> Result<Self, ClockError> {
        chrony.tracking()?;
        let (state, status, maxerror) = kernel();
        assess(state, status, maxerror, 0)?;
        Ok(Self {
            kernel,
            ..Self::new(time, chrony)
        })
    }

    fn new(time: T, chrony: Chrony) -> Self {
        let sharpest = std::iter::repeat_with(|| time.moment())
            .take(REFERENCE_MOMENTS)
            .min_by_key(|moment| moment.uncertainty)
            .unwrap_or_else(|| time.moment());
        let state = Mutex::new(State::new(sharpest));
        Self {
            time,
            state,
            refreshing: Mutex::new(()),
            chrony,
            faults: Faults::default(),
            kernel: read,
        }
    }

    pub fn status(&self) -> ClockStatus {
        let (reference, floor, unreachable_since) = {
            let state = self.state.lock();
            (state.reference, state.floor, state.unreachable_since)
        };
        let sampled = self.sample_kernel();
        let now = self.time.moment();
        let (_, advanced) = reference.next(now);
        // A jump is the next reading's to report.
        let reading = advanced
            .widened(sampled, now)
            .and_then(|raw| floor.peek(raw));
        let monotonic = self.time.monotonic();
        ClockStatus {
            carried: Some(advanced.carried),
            chrony_unreachable: since(unreachable_since, monotonic),
            ..ClockStatus::of(reading, self.faults.counts())
        }
    }

    pub fn refresh(&self) -> Result<(), ClockError> {
        let _refreshing = self.refreshing.lock();
        let started = self.time.monotonic();
        let held = self.state.lock().reference.carry.steps() > 0;
        let read = if held {
            self.chrony.report().map(Some)
        } else {
            self.chrony.tracking().map(|_| None)
        };
        let ended = self.time.monotonic();
        let mut state = self.state.lock();
        let watch = state.watch.take();
        let report = match read {
            Ok(report) => report,
            Err(error) => {
                state.unreachable_since.get_or_insert(started);
                return Err(error.into());
            }
        };
        state.unreachable_since = None;
        if let Some(report) = report {
            (state.reference.carry, state.watch) =
                settle(state.reference.carry, watch, &report, started, ended);
        }
        Ok(())
    }

    pub fn refresh_interval(&self) -> Duration {
        let state = self.state.lock();
        if state.reference.carry.steps() > 0 && state.unreachable_since.is_none() {
            crate::HELD_POLL
        } else {
            crate::POLL
        }
    }

    fn sample_kernel(&self) -> Sampled {
        Sampled {
            before: self.time.monotonic(),
            kernel: (self.kernel)(),
        }
    }

    fn reading(&self) -> Result<Reading, ClockFault> {
        let mut state = self.state.lock();
        let sampled = self.sample_kernel();
        state.read(sampled, self.time.moment())
    }
}

impl<T: TimeSource> Primary for LinuxClock<T> {
    // The reference is copied before the kernel is read: a refresh can release
    // its carry before the reading is made, which would still need it.
    type Sample = (Reference, Sampled);

    fn sample(&self) -> Self::Sample {
        let reference = self.state.lock().reference;
        (reference, self.sample_kernel())
    }

    fn read(&self, (reference, sampled): Self::Sample, now: Moment) -> Result<Reading, ClockFault> {
        self.state.lock().advance(now);
        let (_, advanced) = reference.next(now);
        advanced.reading(sampled, now)
    }

    fn peek(&self, (reference, sampled): Self::Sample, now: Moment) -> Peeked {
        let unreachable_since = self.state.lock().unreachable_since;
        let (_, advanced) = reference.next(now);
        Peeked {
            reading: advanced.reading(sampled, now),
            carried: advanced.carried,
            chrony_unreachable: since(unreachable_since, now.monotonic),
        }
    }

    fn widen(&self, (_, sampled): Self::Sample, over: Reading, now: Moment) {
        self.state.lock().widen(sampled, over, now);
    }

    fn refresh(&self) -> Result<(), ClockError> {
        LinuxClock::refresh(self)
    }

    fn refresh_interval(&self) -> Duration {
        LinuxClock::refresh_interval(self)
    }
}

fn since(at: Option<u64>, monotonic: u64) -> Option<Duration> {
    at.map(|at| Duration::from_nanos(monotonic.saturating_sub(at)))
}

#[expect(
    unsafe_code,
    reason = "adjtimex is the only way to read the kernel's maxerror"
)]
fn read() -> Kernel {
    // SAFETY: `timex` holds only integers, so all zeros is a valid value.
    let mut timex: libc::timex = unsafe { std::mem::zeroed() };
    // SAFETY: modes is 0, so `adjtimex` only reads, into a `timex` it may
    // write.
    let state = unsafe { libc::adjtimex(&mut timex) };
    (state, timex.status, timex.maxerror)
}

// chrony turns the kernel's PLL off when it starts, and timesyncd turns it
// on, as ntpd's kernel discipline does, so a `maxerror` under it isn't chrony's.
fn synchronized(state: c_int, status: c_int) -> bool {
    state != -1
        && state != libc::TIME_ERROR
        && status & libc::STA_UNSYNC == 0
        && status & libc::STA_PLL == 0
}

fn bound(state: c_int, maxerror: c_long) -> u64 {
    let micros = match state {
        -1 => PHASE_LIMIT_MICROS,
        _ => u64::try_from(maxerror).unwrap_or(PHASE_LIMIT_MICROS),
    };
    micros.saturating_mul(1_000)
}

fn assess(state: c_int, status: c_int, maxerror: c_long, step: u64) -> Result<u64, ClockFault> {
    let bound = bound(state, maxerror).saturating_add(step);
    if !synchronized(state, status) || bound > MAX_BOUND {
        return Err(ClockFault::Unsynchronized);
    }
    Ok(bound)
}

fn raw((state, status, maxerror): Kernel, widen: u64, wall: u64) -> Result<Reading, ClockFault> {
    wall::reading(wall, assess(state, status, maxerror, widen)?)
}

impl<T: TimeSource> Clock for LinuxClock<T> {
    fn now(&self) -> Result<Reading, ClockFault> {
        self.faults.record(self.reading())
    }

    fn wait(&self, until: Nanos) -> impl Future<Output = Result<(), ClockFault>> + Send {
        wall::wait(self, until)
    }
}

#[cfg(kani)]
mod verification {
    use super::*;
    use crate::wall::verification::{fits, near};

    #[kani::proof]
    fn a_raw_reading_matches_the_model() {
        const MAX: i128 = u64::MAX as i128;
        let kernel: Kernel = (kani::any(), kani::any(), kani::any());
        let widen: u64 = fits(near([0, i128::from(MAX_BOUND), MAX]));
        let wall: u64 = fits(near([0, MAX]));
        let kb = i128::from(bound(kernel.0, kernel.2));
        let x = (kb + i128::from(widen)).min(MAX);
        let wall_at = i128::from(wall);
        let synced = kernel.0 != -1
            && kernel.0 != libc::TIME_ERROR
            && kernel.1 & libc::STA_UNSYNC == 0
            && kernel.1 & libc::STA_PLL == 0;
        let model = (synced && x <= i128::from(MAX_BOUND))
            .then(|| ((wall_at - x).max(0), (wall_at + x).min(MAX)));
        let reading = raw(kernel, widen, wall)
            .ok()
            .map(|reading| (i128::from(reading.earliest.0), i128::from(reading.latest.0)));
        assert_eq!(reading, model);
    }

    #[kani::proof]
    fn a_reading_compared_with_the_reference_matches_the_model() {
        const MAX: i128 = u64::MAX as i128;
        let start = 1u64 << 62;
        let held: u64 = if kani::any() {
            kani::any::<u32>().into()
        } else {
            u64::MAX - u64::from(kani::any::<u8>())
        };
        let reference = Reference {
            moment: Moment {
                wall: if kani::any() { start } else { u64::MAX },
                monotonic: start,
                unslewed: start,
                uncertainty: fits(near([128, 10_128, MAX])),
            },
            carry: Carry::default().next(held, start),
        };
        let elapsed: u64 = if kani::any() { 64_000_000_000 } else { 0 };
        let uncertainty: u64 = fits(near([128, MAX]));
        let half = |u: u64| (i128::from(u) + 1) / 2;
        let fuzz = (half(reference.moment.uncertainty) + half(uncertainty)).min(MAX);
        let step = 10_000_000;
        let origin = i128::from(reference.moment.wall) + i128::from(elapsed);
        let jump = near([-step - fuzz, -fuzz, 0, fuzz, step + fuzz, -origin]);
        let now = Moment {
            wall: fits(origin + jump),
            monotonic: start + elapsed,
            unslewed: start + elapsed,
            uncertainty,
        };
        let (next, advanced) = reference.next(now);

        let reach = (jump.abs().min(MAX) + fuzz).min(MAX);
        let widening = (i128::from(held) + reach).min(MAX);
        let jumped = jump.abs() > step + fuzz;
        let sharper = i128::from(reference.moment.uncertainty)
            > (2 * i128::from(uncertainty) + 10_000).min(MAX);
        let replaced = sharper || jump.abs() > fuzz;
        let carried = if replaced { widening } else { i128::from(held) };
        assert_eq!(i128::from(advanced.widening), widening);
        assert_eq!(i128::from(advanced.carried), carried);
        assert_eq!(next.carry.steps(), advanced.carried);
        let kept = if replaced { now } else { reference.moment };
        assert_eq!(next.moment, kept);
        assert_eq!(advanced.step.is_err(), jumped);

        let within = |u: u64| {
            let ns: i128 = kani::any();
            kani::assume(-half(u) <= ns && ns <= half(u));
            ns
        };
        let moved = jump - (within(uncertainty) - within(reference.moment.uncertainty));
        assert!((moved.abs() + i128::from(held)).min(MAX) <= widening);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use std::{cell::Cell, sync::Arc};

    use proptest::{
        prelude::*,
        test_runner::{TestCaseError, TestRunner},
    };

    use crate::{
        CrossCheckClock, ManualTime, NtpClock, Refresh, Servers, SystemClock, Unchecked,
        chrony::{
            ChronyError, Source,
            fake::{self, Chronyd, chronyd},
        },
        clock::span,
        crosscheck::CrossCheck,
        wall::Sample,
    };

    type TestResult<T = ()> = Result<T, Box<dyn std::error::Error + Send + Sync>>;

    fn primed(time: &Arc<ManualTime>) -> TestResult<LinuxClock<Arc<ManualTime>>> {
        let (chrony, _) = chronyd(Chronyd::default())?;
        Ok(LinuxClock::prime_from(time.clone(), chrony, synced)?)
    }

    fn built(time: &Arc<ManualTime>, chrony: Chrony) -> LinuxClock<Arc<ManualTime>> {
        LinuxClock::new(time.clone(), chrony)
    }

    const MS: u64 = 1_000_000;
    const START: u64 = 1_766_000_000 * SECOND;
    const NONSELECTABLE: u16 = 1;

    fn holds(reading: Reading, actual: u64) -> bool {
        reading.earliest.0 <= actual && actual <= reading.latest.0
    }

    fn unwidened(kernel: Kernel) -> Sampled {
        Sampled {
            before: u64::MAX,
            kernel,
        }
    }

    fn moment(monotonic: u64, wall: u64, uncertainty: u64) -> Moment {
        Moment {
            wall,
            monotonic,
            unslewed: monotonic,
            uncertainty,
        }
    }

    #[test]
    fn a_clock_is_synchronized_unless_the_kernel_says_otherwise() {
        assert!(synchronized(libc::TIME_OK, 0));
        assert!(!synchronized(-1, 0));
        assert!(!synchronized(libc::TIME_ERROR, 0));
        assert!(!synchronized(libc::TIME_OK, libc::STA_UNSYNC));
        assert!(!synchronized(libc::TIME_OK, libc::STA_PLL));
        assert!(synchronized(libc::TIME_OK, libc::STA_NANO));
    }

    #[test]
    fn the_bound_is_maxerror_unless_it_cannot_be_read() {
        assert_eq!(bound(libc::TIME_OK, 1_500), 1_500_000);
        assert_eq!(bound(-1, 1_500), 16_000_000_000);
        assert_eq!(bound(libc::TIME_OK, -1), 16_000_000_000);
    }

    #[test]
    fn a_step_widens_the_bound_and_an_unsynchronized_clock_faults() {
        assert_eq!(assess(libc::TIME_OK, 0, 1_500, 7), Ok(1_500_007));
        assert_eq!(assess(libc::TIME_OK, 0, 1_000_000, 0), Ok(1_000_000_000));
        assert_eq!(
            assess(libc::TIME_OK, 0, 1_000_000, 1),
            Err(ClockFault::Unsynchronized)
        );
        assert_eq!(
            assess(libc::TIME_OK, libc::STA_UNSYNC, 1_500, 0),
            Err(ClockFault::Unsynchronized)
        );
    }

    mod kernel {
        pub(super) const NTP_PHASE_LIMIT: i64 = 16_000_000;
        pub(super) const MAXFREQ_MICROS_PER_SECOND: i64 = 500;

        #[derive(Clone, Copy)]
        pub(super) struct Ntp {
            pub(super) status: libc::c_int,
            pub(super) time_maxerror: i64,
            pub(super) written_at: u64,
        }

        impl Ntp {
            pub(super) fn ntp_clear(&mut self, now: u64) {
                self.status |= libc::STA_UNSYNC;
                self.time_maxerror = NTP_PHASE_LIMIT;
                self.written_at = now;
            }

            pub(super) fn adjtimex_mod_status_maxerror(
                &mut self,
                status: libc::c_int,
                maxerror: i64,
                now: u64,
            ) {
                self.status = status;
                self.time_maxerror = maxerror;
                self.written_at = now;
            }

            pub(super) fn adjtimex_read(
                self,
                now: u64,
            ) -> (libc::c_int, libc::c_int, libc::c_long) {
                let seconds = i64::try_from(now.saturating_sub(self.written_at) / super::SECOND)
                    .unwrap_or(i64::MAX);
                let second_overflow = self
                    .time_maxerror
                    .saturating_add(seconds.saturating_mul(MAXFREQ_MICROS_PER_SECOND));
                let (status, maxerror) = if second_overflow > NTP_PHASE_LIMIT {
                    (self.status | libc::STA_UNSYNC, NTP_PHASE_LIMIT)
                } else {
                    (self.status, second_overflow)
                };
                let state = if status & libc::STA_UNSYNC == 0 {
                    libc::TIME_OK
                } else {
                    libc::TIME_ERROR
                };
                (state, status, maxerror)
            }
        }
    }

    mod chronyd {
        use super::kernel::Ntp;

        pub(super) const SCHED_C_JUMP_DETECT_THRESHOLD: u64 = 10_000_000_000;
        const CONF_C_MAX_CLOCK_ERROR_PPM: f64 = 1.0;

        pub(super) struct Reference {
            pub(super) our_root_distance_micros: f64,
            pub(super) our_ref_time: u64,
            pub(super) sys_timex_c_sys_status: libc::c_int,
        }

        impl Reference {
            fn reference_c_update_sync_status_max_error(&self, now: u64) -> f64 {
                let elapsed = now.saturating_sub(self.our_ref_time) as f64 / 1e9;
                self.our_root_distance_micros + elapsed * CONF_C_MAX_CLOCK_ERROR_PPM
            }

            fn sys_timex_c_set_sync_status(&self, kernel: &mut Ntp, max_error: f64, now: u64) {
                let offset_register = 0.0;
                let maxerror = (max_error + offset_register) as i64;
                kernel.adjtimex_mod_status_maxerror(self.sys_timex_c_sys_status, maxerror, now);
            }

            pub(super) fn sources_c_src_update_status_synced_unselected(
                &self,
                kernel: &mut Ntp,
                now: u64,
            ) {
                let max_error = self.reference_c_update_sync_status_max_error(now);
                self.sys_timex_c_set_sync_status(kernel, max_error, now);
            }
        }
    }

    #[test]
    fn a_foreign_step_is_carried_until_chrony_has_measured_it() -> TestResult {
        let step = 5 * MS;
        assert!(step < chronyd::SCHED_C_JUMP_DETECT_THRESHOLD);
        let actual_at = |monotonic: u64| START + monotonic;
        let chrony = chronyd::Reference {
            our_root_distance_micros: 300.0,
            our_ref_time: 0,
            sys_timex_c_sys_status: 0,
        };
        let mut kernel = kernel::Ntp {
            status: libc::STA_UNSYNC,
            time_maxerror: kernel::NTP_PHASE_LIMIT,
            written_at: 0,
        };
        chrony.sources_c_src_update_status_synced_unselected(&mut kernel, 0);
        let mut state = State::new(moment(0, actual_at(0), 0));
        let stepped_at = 2 * SECOND + 500 * MS;
        let source_b_packet_at = 10 * SECOND + 500 * MS;
        let source_c_packet_at = 26 * SECOND + 500 * MS;
        let mut missed = Vec::new();
        for second in 1..=40 {
            let now = second * SECOND;
            if (now - SECOND..now).contains(&stepped_at) {
                kernel.ntp_clear(stepped_at);
            }
            for packet in [source_b_packet_at, source_c_packet_at] {
                if (now - SECOND..now).contains(&packet) {
                    chrony.sources_c_src_update_status_synced_unselected(&mut kernel, packet);
                }
            }
            let error = if now > stepped_at { step } else { 0 };
            let seen = moment(now, actual_at(now) + error, 0);
            match state.read(unwidened(kernel.adjtimex_read(now)), seen) {
                Ok(reading) => {
                    let actual = actual_at(now);
                    let by = reading.earliest.0.saturating_sub(actual)
                        + actual.saturating_sub(reading.latest.0);
                    if by > 0 {
                        missed.push((second, by));
                    }
                }
                Err(ClockFault::Unsynchronized) => {}
                Err(fault) => return Err(fault.into()),
            }
        }
        assert_eq!(missed, Vec::new());
        Ok(())
    }

    #[test]
    fn a_step_is_covered_after_the_reading_that_saw_it() -> TestResult {
        let cases = [(5 * MS, 8 * MS, 0, 0), (9 * MS, 2 * MS, MS, MS)];
        for (step, uncertainty, after, before) in cases {
            let mut kernel = kernel::Ntp {
                status: 0,
                time_maxerror: 300,
                written_at: 0,
            };
            let mut state = State::new(moment(0, START + after, uncertainty));
            // The step clears the kernel's state, and chrony, which hasn't
            // measured it, writes its old bound back.
            kernel.ntp_clear(MS);
            kernel.adjtimex_mod_status_maxerror(0, 300, 2 * MS);
            for (now, wall, uncertainty) in [
                (SECOND, START + SECOND - before + step, uncertainty),
                (2 * SECOND, START + 2 * SECOND + step, 0),
                (3 * SECOND, START + 3 * SECOND + step, 0),
            ] {
                let seen = moment(now, wall, uncertainty);
                let reading = state.read(unwidened(kernel.adjtimex_read(now)), seen)?;
                let actual = START + now;
                assert!(holds(reading, actual), "{step} {now} {reading:?}");
            }
        }
        Ok(())
    }

    #[test]
    fn a_reference_is_replaced_only_by_a_clearly_sharper_moment() {
        let at = |uncertainty| moment(0, START, uncertainty);
        let moved = |reference: u64, now: u64, step: u64| {
            let seen = moment(0, START + step, now);
            let (next, advanced) = State::new(at(reference)).reference.next(seen);
            (next.moment.uncertainty, advanced.carried, advanced.widening)
        };
        let against = |reference, now| moved(reference, now, 0);
        // Each moment's half rounds up, as its middle rounds down.
        assert_eq!(against(10_202, 101), (10_202, 0, 5_101 + 51));
        assert_eq!(against(10_203, 101), (101, 5_102 + 51, 5_102 + 51));
        assert_eq!(against(900, 40), (900, 0, 470));
        assert_eq!(moved(900, 40, 470), (900, 0, 940));
        assert_eq!(moved(900, 40, 471), (40, 941, 941));
    }

    struct Widths(Mutex<Vec<u64>>);

    impl TimeSource for Widths {
        fn wall(&self) -> u64 {
            START
        }

        fn monotonic(&self) -> u64 {
            0
        }

        fn unslewed(&self) -> u64 {
            0
        }

        fn moment(&self) -> Moment {
            moment(0, START, self.0.lock().pop().unwrap_or(200))
        }
    }

    #[test]
    fn a_clock_is_built_on_the_sharpest_of_several_moments() -> TestResult {
        let wide = 40_000;
        let widths = vec![wide, wide, wide, wide, wide, 200, wide, wide];
        let (chrony, _) = chronyd(Chronyd::default())?;
        let clock = LinuxClock::new(Widths(Mutex::new(widths)), chrony);
        assert_eq!(clock.state.lock().reference.moment.uncertainty, 200);
        assert_eq!(clock.status().carried, Some(0));
        Ok(())
    }

    #[test]
    fn earliest_holds_as_the_kernel_grows_its_bound_each_second() -> TestResult {
        let kernel = kernel::Ntp {
            status: 0,
            time_maxerror: 300,
            written_at: 0,
        };
        let at = |monotonic: u64| moment(monotonic, START + monotonic, 0);
        let mut state = State::new(at(0));
        let mut read = |now: u64| state.read(unwidened(kernel.adjtimex_read(now)), at(now));
        let before = read(SECOND - 1_000)?;
        let after = read(SECOND)?;
        assert!(after.earliest >= before.earliest, "{before:?} {after:?}");
        Ok(())
    }

    #[test]
    fn earliest_holds_across_a_step_back_of_the_system_clock() -> TestResult {
        let mut state = State::new(moment(0, START + 5 * MS, 0));
        let mut read = |now| state.read(unwidened((libc::TIME_OK, 0, 6_000)), now);
        let before = read(moment(MS, START + 6 * MS, 0))?;
        let after = read(moment(2 * MS, START + 2 * MS, 0))?;
        assert!(after.earliest >= before.earliest, "{before:?} {after:?}");
        Ok(())
    }

    #[test]
    fn a_primed_clock_behind_its_floor_faults_until_it_catches_up() -> TestResult {
        let time = Arc::new(ManualTime::new(wall::wall_nanos()));
        let clock = primed(&time)?;
        let ahead = time.wall() + 2 * SECOND;
        let mut floor = Floor::default();
        floor.hold(span(ahead, ahead))?;
        clock.state.lock().floor = floor;
        let status = clock.status();
        assert!(
            matches!(status.fault, Some(ClockFault::Regressed { .. })),
            "{status:?}"
        );
        assert_eq!(status.faults.regressed, 0);
        assert_eq!(clock.state.lock().floor, floor);
        assert!(matches!(clock.now(), Err(ClockFault::Regressed { .. })));
        assert_eq!(clock.status().faults.regressed, 1);
        time.advance(Duration::from_secs(4));
        assert!(clock.now()?.earliest.0 >= ahead);
        Ok(())
    }

    #[test]
    fn a_status_widens_by_a_step_not_yet_read_and_leaves_the_floor_alone() -> TestResult {
        let time = Arc::new(ManualTime::new(wall::wall_nanos()));
        let clock = primed(&time)?;
        clock.status();
        assert_eq!(clock.state.lock().floor, Floor::default());
        let latest = clock.now()?.latest.0;
        let mut floor = Floor::default();
        floor.hold(span(latest - 3 * MS, latest - 3 * MS))?;
        clock.state.lock().floor = floor;
        time.step(-5_000_000);
        assert_eq!(clock.status().fault, None);
        Ok(())
    }

    #[test]
    fn a_status_reports_a_step_not_yet_read_as_carried() -> TestResult {
        let time = Arc::new(ManualTime::new(START));
        let (chrony, _) = chronyd(Chronyd::default())?;
        let clock = built(&time, chrony);
        time.step(-5_000_000);
        assert_eq!(clock.status().carried, Some(5_000_000));
        assert_eq!(clock.state.lock().reference.carry.steps(), 0);
        Ok(())
    }

    #[test]
    fn a_primed_clocks_earliest_holds_across_a_step() -> TestResult {
        let time = Arc::new(ManualTime::new(wall::wall_nanos()));
        let clock = primed(&time)?;
        let before = clock.now()?;
        time.step(-5_000_000);
        let after = clock.now()?;
        assert!(after.earliest >= before.earliest, "{before:?} {after:?}");
        Ok(())
    }

    #[test]
    fn every_reading_after_a_step_contains_actual_time() -> TestResult {
        let start = wall::wall_nanos();
        let time = Arc::new(ManualTime::new(start));
        let clock = primed(&time)?;
        time.step(8_000_000);
        for _ in 0..3 {
            time.advance(Duration::from_millis(1));
            let actual = time.wall() - 8_000_000;
            let now = clock.now()?;
            assert!(holds(now, actual), "{now:?}");
        }
        time.step(20_000_000);
        assert_eq!(clock.now(), Err(ClockFault::Jumped { by: 20_000_000 }));
        let actual = time.wall() - 28_000_000;
        let now = clock.now()?;
        assert!(holds(now, actual), "{now:?}");
        let status = clock.status();
        assert!(status.width.is_some_and(|width| width >= 56_000_000));
        Ok(())
    }

    #[test]
    fn a_clock_primes_when_chrony_answers_and_the_kernel_is_synchronized() -> TestResult {
        let (state, status, maxerror) = read();
        let time = Arc::new(ManualTime::new(wall::wall_nanos()));
        let (chrony, _) = chronyd(Chronyd::default())?;
        match LinuxClock::prime_from(time.clone(), chrony, read) {
            Ok(_) => assert!(assess(state, status, maxerror, 0).is_ok()),
            Err(error) => assert!(
                matches!(error, ClockError::Fault(ClockFault::Unsynchronized)),
                "{error}"
            ),
        }
        let (silent, _) = chronyd(Chronyd {
            silent: true,
            ..Chronyd::default()
        })?;
        assert!(matches!(
            LinuxClock::prime_from(time, silent, read),
            Err(ClockError::Chrony(ChronyError::Io(_)))
        ));
        Ok(())
    }

    fn source(last: u8, oldest: u64) -> Source {
        Source {
            address: fake::address(last),
            oldest,
        }
    }

    fn report(seconds: u32, sources: Vec<Source>) -> Report {
        Report {
            update: Update::at(seconds),
            synced: true,
            sources,
        }
    }

    #[test]
    fn a_carry_is_held_until_every_sample_chrony_could_combine_postdates_the_step() {
        let carry = Carry::default().next(5 * MS, 10 * SECOND);
        let at = 20 * SECOND;
        let early = report(100, vec![source(1, 3), source(2, 9)]);
        assert_eq!(settle(carry, None, &early, at, at), (carry, None));
        let edge = report(100, vec![source(1, 3), source(2, 7)]);
        let late = at + SECOND - 1;
        assert_eq!(settle(carry, None, &edge, late, late), (carry, None));
        let (held, watch) = settle(carry, None, &edge, at + SECOND, at + SECOND);
        assert_eq!(held, carry);
        assert!(watch.is_some());
        let unsynchronized = Report {
            synced: false,
            ..report(101, vec![source(1, 0)])
        };
        assert_eq!(settle(carry, watch, &unsynchronized, at, at), (carry, None));
        assert_eq!(
            settle(Carry::default(), None, &edge, at, at),
            (Carry::default(), None)
        );
        let back = Carry::default().next(3 * SECOND, 10 * SECOND);
        assert_eq!(
            settle(back, None, &edge, at + SECOND, at + SECOND),
            (back, None)
        );
        let later = at + 3 * SECOND;
        assert!(settle(back, None, &edge, later, later).1.is_some());
    }

    #[test]
    fn a_carry_is_released_at_the_next_update_that_rests_on_those_samples() {
        let carry = Carry::default().next(5 * MS, 10 * SECOND);
        let at = 30 * SECOND;
        let measured = report(100, vec![source(1, 3), source(2, 5)]);
        let (held, watch) = settle(carry, None, &measured, at, at);
        assert_eq!(held, carry);
        let (held, watch) = settle(held, watch, &measured, at + SECOND, at + SECOND);
        assert_eq!(held, carry);
        let updated = report(101, vec![source(2, 0)]);
        let next = at + 2 * SECOND;
        assert_eq!(
            settle(held, watch, &updated, next, next + READ_GAP - SECOND),
            (Carry::default(), None)
        );
    }

    #[test]
    fn a_source_seen_since_the_watch_began_restarts_it() {
        let carry = Carry::default().next(5 * MS, 10 * SECOND);
        let at = 30 * SECOND;
        let (_, watch) = settle(carry, None, &report(100, vec![source(1, 3)]), at, at);
        let joined = report(101, vec![source(1, 0), source(3, 4)]);
        let (held, again) = settle(carry, watch.clone(), &joined, at, at);
        assert_eq!(held, carry);
        assert_ne!(again, watch);
        let restepped = carry.next(MS, 29 * SECOND);
        let (held, _) = settle(restepped, watch, &report(101, vec![source(1, 3)]), at, at);
        assert_eq!(held, restepped);
    }

    #[test]
    fn reads_further_apart_than_the_gap_restart_the_watch() {
        let carry = Carry::default().next(5 * MS, 10 * SECOND);
        let at = 30 * SECOND;
        let (_, watch) = settle(carry, None, &report(100, vec![source(1, 3)]), at, at);
        let updated = report(101, vec![source(1, 0)]);
        let ended = at + 2 * SECOND;
        assert_eq!(
            settle(carry, watch.clone(), &updated, at + SECOND, ended),
            (Carry::default(), None)
        );
        let (held, again) = settle(carry, watch, &updated, at + SECOND, ended + 1);
        assert_eq!(held, carry);
        assert_eq!(again.map(|watch| watch.read), Some(at + SECOND));
    }

    fn measuring(update: u32, since_sample: u32) -> Chronyd {
        Chronyd {
            update: [0, 0, update],
            sources: vec![fake::Source {
                address: fake::address(1),
                since_sample,
                ..fake::Source::default()
            }],
            ..Chronyd::default()
        }
    }

    #[test]
    fn a_refresh_releases_a_step_once_chrony_has_measured_it() -> TestResult {
        let time = Arc::new(ManualTime::new(START));
        let (chrony, state) = chronyd(measuring(100, 0))?;
        let clock = built(&time, chrony);
        time.advance(Duration::from_millis(1));
        let _ = clock.now();
        time.step(5_000_000);
        let _ = clock.now();
        assert_eq!(clock.status().carried, Some(5 * MS));
        time.advance(Duration::from_secs(10));
        if let Ok(mut chronyd) = state.lock() {
            *chronyd = measuring(100, 9);
        }
        clock.refresh()?;
        assert_eq!(clock.status().carried, Some(5 * MS));
        if let Ok(mut chronyd) = state.lock() {
            *chronyd = measuring(100, 3);
        }
        clock.refresh()?;
        assert_eq!(clock.status().carried, Some(5 * MS));
        if let Ok(mut chronyd) = state.lock() {
            chronyd.update = [0, 0, 110];
        }
        clock.refresh()?;
        assert_eq!(clock.status().carried, Some(0));
        clock.refresh()?;
        Ok(())
    }

    #[test]
    fn a_read_chrony_misses_restarts_the_watch() -> TestResult {
        let time = Arc::new(ManualTime::new(START));
        let (chrony, state) = chronyd(measuring(100, 0))?;
        let clock = built(&time, chrony);
        assert_eq!(clock.refresh_interval(), crate::POLL);
        time.step(5_000_000);
        let _ = clock.now();
        assert_eq!(clock.refresh_interval(), crate::HELD_POLL);
        assert_eq!(crate::Refresh::refresh_interval(&clock), crate::HELD_POLL);
        time.advance(Duration::from_secs(10));
        clock.refresh()?;
        let set = |change: &dyn Fn(&mut Chronyd)| {
            if let Ok(mut chronyd) = state.lock() {
                change(&mut chronyd);
            }
        };
        set(&|chronyd| chronyd.silent = true);
        assert!(clock.refresh().is_err());
        assert_eq!(clock.refresh_interval(), crate::POLL);
        set(&|chronyd| {
            chronyd.silent = false;
            chronyd.update = [0, 0, 110];
        });
        clock.refresh()?;
        assert_eq!(clock.status().carried, Some(5 * MS));
        set(&|chronyd| chronyd.update = [0, 0, 120]);
        clock.refresh()?;
        assert_eq!(clock.status().carried, Some(0));
        assert_eq!(clock.refresh_interval(), crate::POLL);
        Ok(())
    }

    #[test]
    fn an_offline_sources_old_samples_hold_the_carry() -> TestResult {
        let time = Arc::new(ManualTime::new(START));
        // Source 2 answered until before the step, and chrony no longer deems
        // it selectable, but keeps its samples for when it answers again.
        let sources = |since_sample, update| Chronyd {
            sources: vec![
                fake::Source {
                    address: fake::address(1),
                    since_sample,
                    ..fake::Source::default()
                },
                fake::Source {
                    address: fake::address(2),
                    state: NONSELECTABLE,
                    since_sample: 600,
                    ..fake::Source::default()
                },
            ],
            update: [0, 0, update],
            ..Chronyd::default()
        };
        let (chrony, state) = chronyd(sources(0, 100))?;
        let clock = built(&time, chrony);
        time.step(5_000_000);
        let _ = clock.now();
        time.advance(Duration::from_secs(10));
        for update in [100, 110] {
            if let Ok(mut chronyd) = state.lock() {
                *chronyd = sources(3, update);
            }
            clock.refresh()?;
        }
        assert_eq!(clock.status().carried, Some(5 * MS));
        Ok(())
    }

    #[test]
    fn an_unreachable_chrony_holds_the_carry_and_says_since_when() -> TestResult {
        let time = Arc::new(ManualTime::new(START));
        let (chrony, state) = chronyd(Chronyd {
            silent: true,
            ..Chronyd::default()
        })?;
        let clock = built(&time, chrony);
        assert!(matches!(
            crate::Refresh::refresh(&clock),
            Err(ClockError::Chrony(_))
        ));
        time.step(5_000_000);
        let _ = clock.now();
        time.advance(Duration::from_secs(30));
        assert!(matches!(clock.refresh(), Err(ClockError::Chrony(_))));
        let status = clock.status();
        assert_eq!(status.carried, Some(5 * MS));
        assert_eq!(status.chrony_unreachable, Some(Duration::from_secs(30)));
        if let Ok(mut chronyd) = state.lock() {
            chronyd.silent = false;
        }
        clock.refresh()?;
        let status = clock.status();
        assert_eq!(
            (status.carried, status.chrony_unreachable),
            (Some(5 * MS), None)
        );
        Ok(())
    }

    #[test]
    fn a_refresh_with_nothing_carried_reads_only_tracking() -> TestResult {
        let time = Arc::new(ManualTime::new(START));
        let (chrony, _) = chronyd(Chronyd {
            sources: vec![fake::Source::default(); 257],
            ..Chronyd::default()
        })?;
        let clock = built(&time, chrony);
        clock.refresh()?;
        time.step(5_000_000);
        let _ = clock.now();
        assert!(matches!(clock.refresh(), Err(ClockError::Chrony(_))));
        Ok(())
    }

    #[test]
    fn a_step_of_the_system_clock_faults_a_primed_clock() -> TestResult {
        let time = Arc::new(ManualTime::new(wall::wall_nanos()));
        let clock = primed(&time)?;
        time.advance(Duration::from_millis(1));
        assert!(clock.now().is_ok());
        time.step(20_000_000);
        assert_eq!(clock.now(), Err(ClockFault::Jumped { by: 20_000_000 }));
        time.advance(Duration::from_millis(1));
        assert!(clock.now().is_ok());
        Ok(())
    }

    #[test]
    fn a_status_reads_the_kernel_without_disturbing_jump_detection() -> TestResult {
        let time = Arc::new(ManualTime::new(wall::wall_nanos()));
        let clock = primed(&time)?;
        time.step(20_000_000);
        let status = clock.status();
        assert!(status.width.is_some_and(|width| width > 0));
        assert_eq!((status.fault, status.faults.jumped), (None, 0));
        assert_eq!(clock.now(), Err(ClockFault::Jumped { by: 20_000_000 }));
        assert_eq!(clock.status().faults.jumped, 1);
        Ok(())
    }

    #[tokio::test]
    async fn a_primed_clock_reads_the_system_clock_and_waits_it_out() -> TestResult {
        if let Ok(clock) = LinuxClock::prime() {
            let before = wall::wall_nanos();
            let now = clock.now()?;
            let after = wall::wall_nanos();
            assert!(now.earliest.0 <= after && before <= now.latest.0);
            assert!((1..=2 * MAX_BOUND).contains(&now.width()));
            let waited = tokio::time::timeout(Duration::from_secs(5), clock.wait(now.latest)).await;
            waited??;
            assert!(clock.now()?.earliest > now.latest);
        }
        Ok(())
    }

    thread_local! {
        static DURING_KERNEL_READ: Cell<Option<Box<dyn FnOnce()>>> = const { Cell::new(None) };
    }

    fn synced() -> Kernel {
        if let Some(run) = DURING_KERNEL_READ.take() {
            run();
        }
        (libc::TIME_OK, 0, 1_000)
    }

    // timesyncd-manager.c sets STA_PLL to slew, and leaves `maxerror` 0.
    fn timesyncd() -> Kernel {
        (libc::TIME_OK, libc::STA_PLL | libc::STA_NANO, 0)
    }

    #[test]
    fn a_clock_isnt_built_on_a_kernel_timesyncd_keeps() -> TestResult {
        let time = Arc::new(ManualTime::new(START));
        let (chrony, _) = chronyd(Chronyd::default())?;
        assert!(matches!(
            LinuxClock::prime_from(time, chrony, timesyncd),
            Err(ClockError::Fault(ClockFault::Unsynchronized))
        ));
        Ok(())
    }

    #[test]
    fn a_running_clock_faults_once_timesyncd_takes_the_kernel_over() -> TestResult {
        let time = Arc::new(ManualTime::new(START));
        let (chrony, _) = chronyd(Chronyd::default())?;
        let mut clock = LinuxClock::prime_from(time, chrony, synced)?;
        assert_eq!(clock.now()?.width(), 2 * MS);
        clock.kernel = timesyncd;
        assert_eq!(clock.status().fault, Some(ClockFault::Unsynchronized));
        assert_eq!(clock.now(), Err(ClockFault::Unsynchronized));
        Ok(())
    }

    #[test]
    fn a_cross_check_serves_ntp_while_timesyncd_keeps_the_kernel() -> TestResult {
        let time = Arc::new(ManualTime::new(START));
        let (chrony, _) = chronyd(Chronyd::default())?;
        let mut primary = built(&time, chrony);
        primary.kernel = timesyncd;
        let sample = Sample {
            offset: 30_000_000,
            bound: 10 * MS,
        };
        let clock = CrossCheck::new(primary, NtpClock::holding(Servers::none(), sample, time));
        let ntp = span(START + 20 * MS, START + 40 * MS);
        assert_eq!(clock.now()?, ntp);
        assert_eq!(
            clock.status().unchecked,
            Some(Unchecked::Kernel(ClockFault::Unsynchronized))
        );
        Ok(())
    }

    fn checked<C: TimeSource + Clone>(
        time: C,
        chrony: Chrony,
        offset: i64,
    ) -> CrossCheck<LinuxClock<C>, C> {
        checked_within(time, chrony, offset, 10 * MS)
    }

    fn checked_within<C: TimeSource + Clone>(
        time: C,
        chrony: Chrony,
        offset: i64,
        bound: u64,
    ) -> CrossCheck<LinuxClock<C>, C> {
        let mut primary = LinuxClock::new(time.clone(), chrony);
        primary.kernel = synced;
        let sample = Sample { offset, bound };
        CrossCheck::new(primary, NtpClock::holding(Servers::none(), sample, time))
    }

    #[test]
    fn a_reading_is_widened_by_an_eighth_of_the_time_since_the_kernel_was_read() {
        let slewed = |before, uncertainty| {
            let sampled = Sampled {
                before,
                kernel: synced(),
            };
            sampled.slewed(moment(1_800, START, uncertainty))
        };
        assert_eq!(slewed(1_000, 0), 100);
        assert_eq!(slewed(1_000, 15), 101);
        assert_eq!(slewed(2_000, 0), 0);
    }

    const SLEWED: u64 = 8_333_333;

    // Each time, the process is paused after it reads the kernel, and chrony
    // slews the system clock past the 1 ms `maxerror` already read.
    fn keeps_actual_time_across_a_slew(
        time: &Arc<ManualTime>,
        now: impl FnOnce() -> Result<Reading, ClockFault>,
        status: impl FnOnce() -> ClockStatus,
    ) -> TestResult {
        let paused = Duration::from_millis(100);
        let pause = || {
            let time = Arc::clone(time);
            DURING_KERNEL_READ.set(Some(Box::new(move || {
                time.advance_slewed(paused, paused + Duration::from_nanos(SLEWED));
            })));
        };
        let actual = time.wall() + 100 * MS;
        pause();
        let read = now()?;
        assert!(holds(read, actual), "actual {actual}, read {read:?}");
        pause();
        let status = status();
        assert!(status.width >= Some(2 * (MS + SLEWED)), "{status:?}");
        Ok(())
    }

    #[test]
    fn a_slew_during_a_reading_keeps_actual_time() -> TestResult {
        let time = Arc::new(ManualTime::new(START));
        let (chrony, _) = chronyd(Chronyd::default())?;
        let mut clock = built(&time, chrony);
        clock.kernel = synced;
        keeps_actual_time_across_a_slew(&time, || clock.now(), || clock.status())
    }

    #[test]
    fn a_slew_during_a_cross_checked_reading_keeps_actual_time() -> TestResult {
        let time = Arc::new(ManualTime::new(START));
        let (chrony, _) = chronyd(Chronyd::default())?;
        // Wide enough that the kernel's reading is served, widened or not.
        let clock = checked_within(time.clone(), chrony, 0, 50 * MS);
        keeps_actual_time_across_a_slew(&time, || clock.now(), || clock.status())
    }

    #[test]
    fn a_disagreement_is_carried_until_chrony_has_measured_after_it() -> TestResult {
        let time = Arc::new(ManualTime::new(START));
        let (chrony, state) = chronyd(measuring(100, 0))?;
        let clock = checked(time.clone(), chrony, 50_000_000);
        let around = |middle: u64, bound: u64| span(middle - bound, middle + bound);
        assert_eq!(clock.now()?, around(START + 50 * MS, 10 * MS));
        assert_eq!(clock.status().carried, Some(61 * MS));
        let set = |chronyd| {
            if let Ok(mut held) = state.lock() {
                *held = chronyd;
            }
        };
        let measured = || -> TestResult {
            time.advance(Duration::from_secs(10));
            set(measuring(100, 9));
            clock.refresh()?;
            set(measuring(100, 3));
            clock.refresh()?;
            assert_eq!(clock.status().carried, Some(61 * MS));
            set(measuring(110, 3));
            clock.refresh()?;
            assert_eq!(clock.status().carried, Some(0));
            Ok(())
        };
        assert_eq!(clock.refresh_interval(), crate::HELD_POLL);
        measured()?;
        // The next sync is due sooner than chrony's next poll.
        assert_eq!(clock.refresh_interval(), Duration::from_secs(54));
        // Still apart, so carried again, over a reference grown by 10 s.
        assert!(clock.now().is_ok());
        assert_eq!(clock.status().carried, Some(66_002_510));
        Ok(())
    }

    #[test]
    fn a_reference_that_agrees_again_releases_nothing() -> TestResult {
        let time = Arc::new(ManualTime::new(START));
        let (chrony, _) = chronyd(Chronyd::default())?;
        let clock = checked(time.clone(), chrony, 50_000_000);
        assert!(clock.now().is_ok());
        time.advance(Duration::from_secs(100));
        let agreeing = Sample {
            offset: 0,
            bound: 10 * MS,
        };
        clock.reference().sampled().add(agreeing)?;
        let now = clock.now()?;
        assert_eq!(now.width(), 20 * MS);
        assert_eq!(clock.status().carried, Some(61 * MS));
        time.step(5_000_000);
        assert!(clock.now().is_ok());
        assert_eq!(clock.status().carried, Some(66 * MS));
        Ok(())
    }

    #[test]
    fn a_status_sees_a_step_no_reading_has_stored() -> TestResult {
        let time = Arc::new(ManualTime::new(START));
        let (chrony, _) = chronyd(Chronyd::default())?;
        let clock = checked(time.clone(), chrony, 0);
        time.step(5_000_000);
        let status = clock.status();
        assert_eq!(
            (status.width, status.carried),
            (Some(12 * MS), Some(5 * MS))
        );
        assert_eq!(clock.now()?.width(), 12 * MS);
        time.step(20_000_000);
        assert_eq!(clock.status().fault, clock.now().err());
        Ok(())
    }

    #[test]
    fn a_widening_reaches_the_far_edge_and_the_kernels_bound() {
        let mut state = State::new(moment(0, START, 2));
        let margin = 1_000_003;
        let mut widen = |early, late, at| {
            let sampled = Sampled {
                before: 0,
                kernel: synced(),
            };
            state.widen(sampled, span(early, late), moment(at, START, 2));
            (state.reference.carry.steps(), state.reference.carry.since())
        };
        assert_eq!(widen(START - 3, START + 9, 1), (margin + 9, 1));
        // Already reached, so the release watch isn't restarted.
        assert_eq!(widen(START - 9, START + 1, 2), (margin + 9, 1));
        assert_eq!(widen(START - 12, START - 10, 3), (margin + 12, 3));
    }

    #[tokio::test]
    async fn a_system_clock_runs_its_cross_checked_clock() -> TestResult {
        let (chrony, state) = chronyd(Chronyd::default())?;
        // Far enough apart that preemption between two reads can't close it.
        let checked = checked(OsTime, chrony, 500_000_000);
        let clock = SystemClock::CrossCheck(CrossCheckClock::of(checked));
        assert!(clock.refresh_interval() <= crate::POLL);
        let now = clock.now()?;
        assert!(now.earliest.0 > wall::wall_nanos());
        assert!(clock.status().carried.is_some_and(|carried| carried > 0));
        assert_eq!(clock.refresh_interval(), crate::HELD_POLL);
        assert_eq!(Refresh::refresh_interval(&clock), crate::HELD_POLL);
        clock.refresh()?;
        if let SystemClock::CrossCheck(checked) = &clock {
            assert_eq!(Refresh::refresh_interval(checked), crate::HELD_POLL);
            Refresh::refresh(checked)?;
        }
        tokio::time::timeout(Duration::from_secs(5), clock.wait(now.latest)).await??;
        assert!(clock.now()?.earliest > now.latest);
        if let Ok(mut chronyd) = state.lock() {
            chronyd.silent = true;
        }
        assert!(matches!(clock.refresh(), Err(ClockError::Chrony(_))));
        if let SystemClock::CrossCheck(checked) = &clock {
            assert!(Refresh::refresh(checked).is_err());
        }
        Ok(())
    }

    #[test]
    fn a_cross_check_without_its_reference_isnt_built() -> TestResult {
        let (chrony, _) = chronyd(Chronyd::default())?;
        let primary = LinuxClock::new(OsTime, chrony);
        let none = Servers::none();
        assert!(matches!(
            CrossCheckClock::over(primary, none, OsTime),
            Err(ClockError::NoServers)
        ));
        Ok(())
    }

    #[derive(Clone, Debug)]
    enum Event {
        Read(u64, f64, f64),
        Step(i64),
        Measure(u8, bool),
        Update(prop::sample::Index),
        Refresh(u64),
        Cycle(u8, bool, [u64; 2], prop::sample::Index),
    }

    fn events() -> impl Strategy<Value = Vec<Event>> {
        let uncertainty = prop_oneof![0u64..2, 0u64..400, 0u64..30_000, 0..8 * MS];
        let step = 12 * MS.cast_signed();
        let long = 5 * SECOND.cast_signed();
        let index = any::<prop::sample::Index>;
        let event = prop_oneof![
            5 => (uncertainty, -1.0..=1.0f64, -1.0..=1.0f64)
                .prop_map(|(u, at, error)| Event::Read(u, at, error)),
            2 => prop_oneof![-600..600i64, -step..step, -long..long].prop_map(Event::Step),
            2 => (0..SOURCES, any::<bool>()).prop_map(|(source, prune)| Event::Measure(source, prune)),
            1 => index().prop_map(Event::Update),
            2 => (0..4u64).prop_map(Event::Refresh),
            4 => (
                prop_oneof![3 => Just((1u8 << SOURCES) - 1), 1 => 0..1u8 << SOURCES],
                prop::bool::weighted(0.8),
                [0..12u64, 0..8u64],
                index(),
            )
                .prop_map(|(mask, prune, waits, which)| Event::Cycle(mask, prune, waits, which)),
        ];
        proptest::collection::vec(event, 1..60)
    }

    const SOURCES: u8 = 3;
    const MAXERROR: u64 = 300_000;

    #[derive(Clone, Copy)]
    struct Taken {
        wall: u64,
        offset: i64,
    }

    // chrony and the clocks it reads. `offset` is how far the system clock is
    // ahead of the monotonic clock, `taken_in` what it was where chrony's
    // estimate has it, so A12 puts actual time within `maxerror` and their
    // difference of the system clock.
    struct Run {
        state: State,
        monotonic: u64,
        offset: i64,
        referenced: i64,
        held: Vec<Vec<Taken>>,
        taken_in: i64,
        mark: u32,
        released: bool,
    }

    impl Run {
        fn new() -> Self {
            let first = Taken {
                wall: START,
                offset: 0,
            };
            Self {
                state: State::new(moment(0, START, 0)),
                monotonic: 0,
                offset: 0,
                referenced: 0,
                held: (0..SOURCES).map(|_| vec![first]).collect(),
                taken_in: 0,
                mark: 100,
                released: false,
            }
        }

        fn wall(&self) -> u64 {
            (START + self.monotonic).wrapping_add_signed(self.offset)
        }

        fn read(&mut self, uncertainty: u64, at: f64, error: f64) -> Result<(), TestCaseError> {
            self.monotonic += SECOND;
            let at = (at * uncertainty.div_ceil(2) as f64) as i64;
            let now = moment(
                self.monotonic,
                self.wall().wrapping_add_signed(at),
                uncertainty,
            );
            let served = self.state.read(unwidened((libc::TIME_OK, 0, 300)), now);
            prop_assert!(
                !matches!(served, Err(ClockFault::Regressed { .. })),
                "{served:?}"
            );
            if self.state.reference.moment == now {
                self.referenced = self.offset;
            }
            let error = (error * MAXERROR as f64) as i64;
            let actual = now
                .wall
                .wrapping_add_signed(self.taken_in - self.offset - error);
            if let Ok(reading) = served {
                prop_assert!(holds(reading, actual), "{reading:?} {actual}");
            }
            Ok(())
        }

        // chrony measures only where a reading has seen the system clock
        // stand, which leaves out E53.
        fn measure(&mut self, source: u8, prune: bool) {
            if self.offset != self.referenced {
                return;
            }
            let taken = Taken {
                wall: self.wall(),
                offset: self.offset,
            };
            if let Some(samples) = self.held.get_mut(usize::from(source)) {
                if prune {
                    samples.clear();
                }
                samples.push(taken);
            }
        }

        fn update(&mut self, which: prop::sample::Index) {
            let taken_in = which.get(&self.held.concat()).offset;
            // Slewing back takes the monotonic clock as long as it loses.
            self.monotonic += u64::try_from(self.taken_in - taken_in).unwrap_or(0);
            self.taken_in = taken_in;
            self.mark += 1;
        }

        // A step back of seconds that no reading has seen makes old samples
        // look younger by more than the rule allows for, so chrony isn't asked
        // then.
        fn refresh(&mut self, after: u64) {
            self.monotonic += after * SECOND;
            if self.referenced - self.offset > SECOND.cast_signed() {
                return;
            }
            let carry = self.state.reference.carry;
            if carry.steps() == 0 {
                return;
            }
            let wall = self.wall();
            let sources = (0..SOURCES)
                .zip(&self.held)
                .filter_map(|(last, samples)| {
                    let oldest = samples
                        .iter()
                        .map(|taken| wall.saturating_sub(taken.wall) / SECOND)
                        .max()?;
                    Some(source(last, oldest))
                })
                .collect();
            let report = report(self.mark, sources);
            let watch = self.state.watch.take();
            let at = self.monotonic;
            (self.state.reference.carry, self.state.watch) = settle(carry, watch, &report, at, at);
            self.released |= self.state.reference.carry.steps() == 0;
        }

        fn apply(&mut self, event: Event) -> Result<(), TestCaseError> {
            match event {
                Event::Read(uncertainty, at, error) => self.read(uncertainty, at, error)?,
                Event::Step(by) => self.offset += by,
                Event::Measure(source, prune) => self.measure(source, prune),
                Event::Update(which) => self.update(which),
                Event::Refresh(after) => self.refresh(after),
                Event::Cycle(mask, prune, [before, after], which) => {
                    self.read(0, 0.0, 0.0)?;
                    self.monotonic += before * SECOND;
                    for source in (0..SOURCES).filter(|source| mask & (1 << source) != 0) {
                        self.measure(source, prune);
                    }
                    self.refresh(after);
                    self.update(which);
                    self.refresh(1);
                    self.read(0, 0.0, 0.0)?;
                }
            }
            Ok(())
        }
    }

    // `Linux.bracketed`, with `settle` deciding each release from the reports
    // of a simulated chrony.
    #[test]
    fn a_reading_contains_actual_time_across_steps_and_releases() -> TestResult {
        let cases = ProptestConfig::default().cases.max(4096);
        let released = Cell::new(0);
        let mut runner = TestRunner::new(ProptestConfig {
            cases,
            failure_persistence: None,
            ..ProptestConfig::default()
        });
        runner.run(&events(), |events| {
            let mut run = Run::new();
            for event in events {
                run.apply(event)?;
            }
            released.set(released.get() + u32::from(run.released));
            Ok(())
        })?;
        assert!(
            released.get() > cases / 2,
            "{} of {cases} runs released",
            released.get()
        );
        Ok(())
    }

    type Raced = Arc<CrossCheck<LinuxClock<Arc<ManualTime>>, Arc<ManualTime>>>;

    fn about_to_release() -> TestResult<(Arc<ManualTime>, Raced, impl FnOnce() + 'static)> {
        let time = Arc::new(ManualTime::new(START));
        let (chrony, state) = chronyd(measuring(100, 0))?;
        let clock = Arc::new(checked(time.clone(), chrony, 0));
        clock.now()?;
        time.step(5_000_000);
        clock.now()?;
        time.advance(Duration::from_secs(10));
        if let Ok(mut chronyd) = state.lock() {
            *chronyd = measuring(100, 3);
        }
        clock.refresh()?;
        assert_eq!(clock.status().carried, Some(5 * MS));
        let refreshed = Arc::clone(&clock);
        let release = move || {
            if let Ok(mut chronyd) = state.lock() {
                chronyd.update = [0, 0, 110];
            }
            assert!(refreshed.refresh().is_ok());
        };
        Ok((time, clock, release))
    }

    #[test]
    fn a_release_during_a_cross_checked_reading_keeps_actual_time() -> TestResult {
        let (time, clock, release) = about_to_release()?;
        DURING_KERNEL_READ.set(Some(Box::new(release)));
        let actual = time.wall() - 5 * MS;
        let raced = clock.now()?;
        assert!(holds(raced, actual), "actual {actual}, raced {raced:?}");
        assert_eq!(clock.status().carried, Some(0));
        Ok(())
    }

    #[test]
    fn a_step_after_a_release_during_a_reading_adds_to_what_was_released() -> TestResult {
        let (time, clock, release) = about_to_release()?;
        let stepping = Arc::clone(&time);
        DURING_KERNEL_READ.set(Some(Box::new(move || {
            release();
            stepping.step(3_000_000);
        })));
        let actual = time.wall() - 5 * MS;
        let raced = clock.now()?;
        assert!(holds(raced, actual), "actual {actual}, raced {raced:?}");
        assert_eq!(clock.status().carried, Some(3 * MS));
        Ok(())
    }

    #[test]
    fn a_status_with_a_release_during_it_reports_what_was_released() -> TestResult {
        let (_, clock, release) = about_to_release()?;
        DURING_KERNEL_READ.set(Some(Box::new(release)));
        let raced = clock.status();
        assert_eq!(raced.carried, Some(5 * MS));
        assert!(raced.width >= Some(10 * MS), "{raced:?}");
        assert_eq!(clock.status().carried, Some(0));
        Ok(())
    }
}
