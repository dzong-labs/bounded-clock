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

// A source chrony combines at an update is reachable or selectable at a
// read this close to it, unless polled eight times in this span.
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

type Kernel = (c_int, c_int, c_long);

#[derive(Clone, Copy)]
struct Advanced {
    slack: Result<u64, ClockFault>,
    carried: u64,
}

impl Advanced {
    fn reading(self, kernel: Kernel, wall: u64) -> Result<Reading, ClockFault> {
        raw(kernel, self.carried.saturating_add(self.slack?), wall)
    }
}

#[derive(Clone, Copy, Debug)]
struct Last {
    moment: Moment,
    carry: Carry,
}

impl Last {
    fn next(self, now: Moment) -> (Self, Advanced) {
        let moved = i128::from(now.wall) - i128::from(self.moment.wall);
        let elapsed = Duration::from_nanos(now.monotonic.saturating_sub(self.moment.monotonic));
        let slack = self.moment.uncertainty.saturating_add(now.uncertainty);
        let step = wall::step(moved - wall::nanos(elapsed), slack, SLEWED_TOGETHER);
        let carry = self.carry.next(wall::stepped(step, slack), now.monotonic);
        let advanced = Advanced {
            slack: step.map(|_| slack),
            carried: carry.steps(),
        };
        (Self { moment: now, carry }, advanced)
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
    last: Last,
    watch: Option<Watch>,
    unreachable_since: Option<u64>,
    floor: Floor,
}

impl State {
    fn new(moment: Moment) -> Self {
        Self {
            last: Last {
                moment,
                carry: Carry::default(),
            },
            watch: None,
            unreachable_since: None,
            floor: Floor::default(),
        }
    }

    fn read(&mut self, kernel: Kernel, now: Moment) -> Result<Reading, ClockFault> {
        let raw = self.unfloored(kernel, now)?;
        self.floor.hold(raw)
    }

    fn unfloored(&mut self, kernel: Kernel, now: Moment) -> Result<Reading, ClockFault> {
        let (next, advanced) = self.last.next(now);
        self.last = next;
        advanced.reading(kernel, now.wall)
    }

    // `now.wall` was read within its uncertainty of the instant `over` is
    // about.
    fn widen(&mut self, (state, _, maxerror): Kernel, over: Reading, now: Moment) {
        let margin = bound(state, maxerror).saturating_add(now.uncertainty);
        let carry = self.last.carry;
        self.last.carry = carry.covering(over, now.wall, margin, now.monotonic);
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
    pub fn detect() -> Result<Self, ClockError> {
        Self::detect_with(OsTime)
    }
}

impl<T: TimeSource> LinuxClock<T> {
    pub fn detect_with(time: T) -> Result<Self, ClockError> {
        Self::detect_from(time, Chrony::local())
    }

    fn detect_from(time: T, chrony: Chrony) -> Result<Self, ClockError> {
        chrony.tracking()?;
        let (state, status, maxerror) = read();
        assess(state, status, maxerror, 0)?;
        Ok(Self::new(time, chrony))
    }

    fn new(time: T, chrony: Chrony) -> Self {
        let state = Mutex::new(State::new(time.moment()));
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
        let (last, floor, unreachable_since) = {
            let state = self.state.lock();
            (state.last, state.floor, state.unreachable_since)
        };
        let kernel = (self.kernel)();
        let now = self.time.moment();
        let (_, advanced) = last.next(now);
        // A jump is the next reading's to report.
        let calm = Advanced {
            slack: Ok(advanced.slack.unwrap_or_default()),
            ..advanced
        };
        let reading = calm
            .reading(kernel, now.wall)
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
        let held = self.state.lock().last.carry.steps() > 0;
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
            (state.last.carry, state.watch) =
                settle(state.last.carry, watch, &report, started, ended);
        }
        Ok(())
    }

    pub fn refresh_interval(&self) -> Duration {
        let state = self.state.lock();
        if state.last.carry.steps() > 0 && state.unreachable_since.is_none() {
            crate::HELD_POLL
        } else {
            crate::POLL
        }
    }

    fn reading(&self) -> Result<Reading, ClockFault> {
        let mut state = self.state.lock();
        let kernel = (self.kernel)();
        state.read(kernel, self.time.moment())
    }
}

impl<T: TimeSource> Primary for LinuxClock<T> {
    type Sample = Kernel;

    fn sample(&self) -> Kernel {
        (self.kernel)()
    }

    fn read(&self, kernel: Kernel, now: Moment) -> Result<Reading, ClockFault> {
        self.state.lock().unfloored(kernel, now)
    }

    fn peek(&self, kernel: Kernel, now: Moment) -> Peeked {
        let (last, unreachable_since) = {
            let state = self.state.lock();
            (state.last, state.unreachable_since)
        };
        let (_, advanced) = last.next(now);
        Peeked {
            reading: advanced.reading(kernel, now.wall),
            carried: advanced.carried,
            chrony_unreachable: since(unreachable_since, now.monotonic),
        }
    }

    fn widen(&self, kernel: Kernel, over: Reading, now: Moment) {
        self.state.lock().widen(kernel, over, now);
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

fn synchronized(state: c_int, status: c_int) -> bool {
    state != -1 && state != libc::TIME_ERROR && status & libc::STA_UNSYNC == 0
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
    fn a_reading_widens_by_its_jump_and_the_carry() {
        let start = 1u64 << 62;
        let carried: u64 = kani::any::<u32>().into();
        let carry = Carry::default().next(carried, start);
        let last = Last {
            moment: Moment {
                wall: start,
                monotonic: start,
                unslewed: start,
                uncertainty: kani::any::<u8>().into(),
            },
            carry,
        };
        let uncertainty: u64 = kani::any::<u8>().into();
        let slack = i128::from(last.moment.uncertainty) + i128::from(uncertainty);
        let elapsed: u64 = if kani::any() { 64_000_000_000 } else { 0 };
        let jump = if kani::any() { 1 } else { -1 } * near([0, 10_000_000]);
        let now = Moment {
            wall: fits(i128::from(start + elapsed) + jump),
            monotonic: start + elapsed,
            unslewed: start + elapsed,
            uncertainty,
        };
        let (_, advanced) = last.next(now);
        let Ok(slack_ok) = advanced.slack else {
            assert!(jump.abs() > 10_000_000 + slack);
            return;
        };
        assert_eq!(i128::from(slack_ok), slack);
        let widen = advanced.carried.saturating_add(slack_ok);
        if widen <= MAX_BOUND {
            assert!(jump.unsigned_abs() <= u128::from(widen));
            assert!(last.carry.steps() <= widen);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use std::sync::Arc;

    use crate::{
        CrossCheckClock, ManualTime, NtpClock, Refresh, Servers, SystemClock,
        chrony::{
            ChronyError, Source,
            fake::{self, Chronyd, chronyd},
        },
        clock::span,
        crosscheck::CrossCheck,
        wall::Sample,
    };

    type TestResult<T = ()> = Result<T, Box<dyn std::error::Error + Send + Sync>>;

    fn detected(time: &Arc<ManualTime>) -> TestResult<Option<LinuxClock<Arc<ManualTime>>>> {
        let (chrony, _) = chronyd(Chronyd::default())?;
        Ok(LinuxClock::detect_from(time.clone(), chrony).ok())
    }

    fn built(time: &Arc<ManualTime>, chrony: Chrony) -> LinuxClock<Arc<ManualTime>> {
        LinuxClock::new(time.clone(), chrony)
    }

    const MS: u64 = 1_000_000;
    const START: u64 = 1_766_000_000 * SECOND;

    #[test]
    fn a_clock_is_synchronized_unless_the_kernel_says_otherwise() {
        assert!(synchronized(libc::TIME_OK, 0));
        assert!(!synchronized(-1, 0));
        assert!(!synchronized(libc::TIME_ERROR, 0));
        assert!(!synchronized(libc::TIME_OK, libc::STA_UNSYNC));
        assert!(synchronized(libc::TIME_OK, libc::STA_PLL));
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
            sys_timex_c_sys_status: libc::STA_PLL,
        };
        let mut kernel = kernel::Ntp {
            status: libc::STA_UNSYNC,
            time_maxerror: kernel::NTP_PHASE_LIMIT,
            written_at: 0,
        };
        chrony.sources_c_src_update_status_synced_unselected(&mut kernel, 0);
        let moment = |monotonic: u64, error: u64| Moment {
            wall: actual_at(monotonic) + error,
            monotonic,
            unslewed: monotonic,
            uncertainty: 0,
        };
        let mut state = State::new(moment(0, 0));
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
            match state.read(kernel.adjtimex_read(now), moment(now, error)) {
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
    fn earliest_holds_as_the_kernel_grows_its_bound_each_second() -> TestResult {
        let kernel = kernel::Ntp {
            status: libc::STA_PLL,
            time_maxerror: 300,
            written_at: 0,
        };
        let moment = |monotonic: u64| Moment {
            wall: START + monotonic,
            monotonic,
            unslewed: monotonic,
            uncertainty: 0,
        };
        let mut state = State::new(moment(0));
        let mut read = |now: u64| state.read(kernel.adjtimex_read(now), moment(now));
        let before = read(SECOND - 1_000)?;
        let after = read(SECOND)?;
        assert!(after.earliest >= before.earliest, "{before:?} {after:?}");
        Ok(())
    }

    #[test]
    fn earliest_holds_across_a_step_back_of_the_system_clock() -> TestResult {
        let moment = |monotonic: u64, wall: u64| Moment {
            wall,
            monotonic,
            unslewed: monotonic,
            uncertainty: 0,
        };
        let mut state = State::new(moment(0, START + 5 * MS));
        let mut read = |now| state.read((libc::TIME_OK, 0, 6_000), now);
        let before = read(moment(MS, START + 6 * MS))?;
        let after = read(moment(2 * MS, START + 2 * MS))?;
        assert!(after.earliest >= before.earliest, "{before:?} {after:?}");
        Ok(())
    }

    #[test]
    fn a_detected_clock_behind_its_floor_faults_until_it_catches_up() -> TestResult {
        let time = Arc::new(ManualTime::new(wall::wall_nanos()));
        if let Some(clock) = detected(&time)? {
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
        }
        Ok(())
    }

    #[test]
    fn a_status_widens_by_a_step_not_yet_read_and_leaves_the_floor_alone() -> TestResult {
        let time = Arc::new(ManualTime::new(wall::wall_nanos()));
        if let Some(clock) = detected(&time)? {
            clock.status();
            assert_eq!(clock.state.lock().floor, Floor::default());
            let latest = clock.now()?.latest.0;
            let mut floor = Floor::default();
            floor.hold(span(latest - 3 * MS, latest - 3 * MS))?;
            clock.state.lock().floor = floor;
            time.step(-5_000_000);
            assert_eq!(clock.status().fault, None);
        }
        Ok(())
    }

    #[test]
    fn a_status_reports_a_step_not_yet_read_as_carried() -> TestResult {
        let time = Arc::new(ManualTime::new(START));
        let (chrony, _) = chronyd(Chronyd::default())?;
        let clock = built(&time, chrony);
        time.step(-5_000_000);
        assert_eq!(clock.status().carried, Some(5_000_000));
        assert_eq!(clock.state.lock().last.carry.steps(), 0);
        Ok(())
    }

    #[test]
    fn a_detected_clocks_earliest_holds_across_a_step() -> TestResult {
        let time = Arc::new(ManualTime::new(wall::wall_nanos()));
        let Some(clock) = detected(&time)? else {
            eprintln!("SKIPPED: kernel {:?}", read());
            return Ok(());
        };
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
        if let Some(clock) = detected(&time)? {
            time.step(8_000_000);
            for _ in 0..3 {
                time.advance(Duration::from_millis(1));
                let actual = time.wall() - 8_000_000;
                let now = clock.now()?;
                assert!(
                    now.earliest.0 <= actual && actual <= now.latest.0,
                    "{now:?}"
                );
            }
            time.step(20_000_000);
            assert_eq!(clock.now(), Err(ClockFault::Jumped { by: 20_000_000 }));
            let actual = time.wall() - 28_000_000;
            let now = clock.now()?;
            assert!(
                now.earliest.0 <= actual && actual <= now.latest.0,
                "{now:?}"
            );
            let status = clock.status();
            assert!(status.width.is_some_and(|width| width >= 56_000_000));
        }
        Ok(())
    }

    #[test]
    fn a_clock_is_detected_when_chrony_answers_and_the_kernel_is_synchronized() -> TestResult {
        let (state, status, maxerror) = read();
        let time = Arc::new(ManualTime::new(wall::wall_nanos()));
        let (chrony, _) = chronyd(Chronyd::default())?;
        match LinuxClock::detect_from(time.clone(), chrony) {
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
            LinuxClock::detect_from(time, silent),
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
    fn a_step_of_the_system_clock_faults_a_detected_clock() -> TestResult {
        let time = Arc::new(ManualTime::new(wall::wall_nanos()));
        if let Some(clock) = detected(&time)? {
            time.advance(Duration::from_millis(1));
            assert!(clock.now().is_ok());
            time.step(20_000_000);
            assert_eq!(clock.now(), Err(ClockFault::Jumped { by: 20_000_000 }));
            time.advance(Duration::from_millis(1));
            assert!(clock.now().is_ok());
        }
        Ok(())
    }

    #[test]
    fn a_status_reads_the_kernel_without_disturbing_jump_detection() -> TestResult {
        let time = Arc::new(ManualTime::new(wall::wall_nanos()));
        if let Some(clock) = detected(&time)? {
            time.step(20_000_000);
            let status = clock.status();
            assert!(status.width.is_some_and(|width| width > 0));
            assert_eq!((status.fault, status.faults.jumped), (None, 0));
            assert_eq!(clock.now(), Err(ClockFault::Jumped { by: 20_000_000 }));
            assert_eq!(clock.status().faults.jumped, 1);
        }
        Ok(())
    }

    #[tokio::test]
    async fn a_detected_clock_reads_the_system_clock_and_waits_it_out() -> TestResult {
        if let Ok(clock) = LinuxClock::detect() {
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

    fn synced() -> Kernel {
        (libc::TIME_OK, 0, 1_000)
    }

    fn checked<C: TimeSource + Clone>(
        time: C,
        chrony: Chrony,
        offset: i64,
    ) -> CrossCheck<LinuxClock<C>, C> {
        let mut primary = LinuxClock::new(time.clone(), chrony);
        primary.kernel = synced;
        let sample = Sample {
            offset,
            bound: 10 * MS,
        };
        CrossCheck::new(primary, NtpClock::holding(Servers::none(), sample, time))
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
        let moment = |monotonic| Moment {
            wall: START,
            monotonic,
            unslewed: monotonic,
            uncertainty: 2,
        };
        let mut state = State::new(moment(0));
        let margin = 1_000_002;
        let mut widen = |early, late, at| {
            state.widen(synced(), span(early, late), moment(at));
            (state.last.carry.steps(), state.last.carry.since())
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
}
