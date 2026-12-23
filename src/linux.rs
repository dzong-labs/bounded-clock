use std::{future::Future, time::Duration};

use parking_lot::Mutex;

use crate::{Clock, ClockFault, Nanos, Reading};
use libc::{c_int, c_long};

use crate::{
    ClockStatus, Moment, OsTime, TimeSource,
    status::Faults,
    wall::{self, Carry, MAX_BOUND},
};

const PHASE_LIMIT_MICROS: u64 = 16_000_000;

#[derive(Debug)]
pub struct LinuxClock<T = OsTime> {
    time: T,
    last: Mutex<Last>,
    faults: Faults,
}

const SLEWED_TOGETHER: u64 = 0;

struct Advanced {
    slack: Result<u64, ClockFault>,
    carried: u64,
}

#[derive(Clone, Copy, Debug)]
struct Last {
    moment: Moment,
    kernel: u64,
    carry: Carry,
}

impl Last {
    fn next(self, kernel: u64, now: Moment) -> (Self, Advanced) {
        let moved = i128::from(now.wall) - i128::from(self.moment.wall);
        let elapsed = Duration::from_nanos(now.monotonic.saturating_sub(self.moment.monotonic));
        let slack = self.moment.uncertainty.saturating_add(now.uncertainty);
        let step = wall::step(moved - wall::nanos(elapsed), slack, SLEWED_TOGETHER);
        let dropped = kernel < self.kernel;
        let carry = self
            .carry
            .next(wall::stepped(step, slack), dropped, now.monotonic);
        let next = Self {
            moment: now,
            kernel,
            carry,
        };
        let advanced = Advanced {
            slack: step.map(|_| slack),
            carried: carry.at(now.monotonic),
        };
        (next, advanced)
    }

    fn advance(&mut self, time: &impl TimeSource) -> (c_int, c_int, c_long, Moment, Advanced) {
        let (state, status, maxerror) = read();
        let now = time.moment();
        let (next, advanced) = self.next(bound(state, maxerror), now);
        *self = next;
        (state, status, maxerror, now, advanced)
    }
}

impl LinuxClock {
    pub fn detect() -> Option<Self> {
        Self::detect_with(OsTime)
    }
}

impl<T: TimeSource> LinuxClock<T> {
    pub fn detect_with(time: T) -> Option<Self> {
        let (state, status, maxerror) = read();
        assess(state, status, maxerror, 0).ok()?;
        let last = Mutex::new(Last {
            moment: time.moment(),
            kernel: bound(state, maxerror),
            carry: Carry::default(),
        });
        Some(Self {
            time,
            last,
            faults: Faults::default(),
        })
    }

    pub fn status(&self) -> ClockStatus {
        let (state, status, maxerror) = read();
        let last = *self.last.lock();
        let carried = last.carry.at(self.time.monotonic());
        let reading = assess(state, status, maxerror, carried)
            .and_then(|bound| wall::reading(self.time.wall(), bound));
        ClockStatus::of(reading, self.faults.counts())
    }

    fn reading(&self) -> Result<Reading, ClockFault> {
        let (state, status, maxerror, now, advanced) = self.last.lock().advance(&self.time);
        let widen = advanced.carried.saturating_add(advanced.slack?);
        wall::reading(now.wall, assess(state, status, maxerror, widen)?)
    }
}

#[expect(
    unsafe_code,
    reason = "adjtimex is the only way to read the kernel's maxerror"
)]
fn read() -> (c_int, c_int, c_long) {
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
        let carry = Carry::default().next(carried, false, start);
        let carry = if kani::any() {
            carry.next(0, true, start).next(0, true, start)
        } else {
            carry
        };
        let last = Last {
            moment: Moment {
                wall: start,
                monotonic: start,
                uncertainty: kani::any::<u8>().into(),
            },
            kernel: kani::any::<u8>().into(),
            carry,
        };
        let uncertainty: u64 = kani::any::<u8>().into();
        let slack = i128::from(last.moment.uncertainty) + i128::from(uncertainty);
        let elapsed: u64 = if kani::any() { 64_000_000_000 } else { 0 };
        let jump = if kani::any() { 1 } else { -1 } * near([0, 10_000_000]);
        let now = Moment {
            wall: fits(i128::from(start + elapsed) + jump),
            monotonic: start + elapsed,
            uncertainty,
        };
        let (_, advanced) = last.next(kani::any::<u8>().into(), now);
        let Ok(slack_ok) = advanced.slack else {
            assert!(jump.abs() > 10_000_000 + slack);
            return;
        };
        assert_eq!(i128::from(slack_ok), slack);
        let widen = advanced.carried.saturating_add(slack_ok);
        if widen <= MAX_BOUND {
            assert!(jump.unsigned_abs() <= u128::from(widen));
            assert!(last.carry.at(now.monotonic) <= widen);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    type TestResult<T = ()> = Result<T, Box<dyn std::error::Error + Send + Sync>>;

    const MS: u64 = 1_000_000;
    const SECOND: u64 = wall::SECOND;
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

    #[test]
    fn a_step_is_carried_until_the_kernels_bound_drops_twice() {
        let ms = 1_000_000;
        let at = |millis: u64, stepped: u64| Moment {
            wall: (millis + stepped) * ms,
            monotonic: millis * ms,
            uncertainty: 0,
        };
        let mut last = Last {
            moment: at(0, 0),
            kernel: 2 * ms,
            carry: Carry::default(),
        };
        let mut read = |kernel: u64, now: Moment| {
            let (next, advanced) = last.next(kernel, now);
            last = next;
            assert_eq!(advanced.slack, Ok(0));
            advanced.carried
        };
        assert_eq!(read(2 * ms, at(1, 5)), 5 * ms);
        assert_eq!(read(2 * ms, at(101, 5)), 5 * ms);
        assert_eq!(read(3 * ms, at(201, 5)), 5 * ms);
        assert_eq!(read(2 * ms, at(301, 5)), 5 * ms);
        assert_eq!(read(ms, at(401, 5)), 5 * ms);
        assert_eq!(read(ms, at(501, 5)), 0);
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
            uncertainty: 0,
        };
        let (_, _, maxerror) = kernel.adjtimex_read(0);
        let mut last = Last {
            moment: moment(0, 0),
            kernel: bound(libc::TIME_OK, maxerror),
            carry: Carry::default(),
        };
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
            let (state, status, maxerror) = kernel.adjtimex_read(now);
            let (next, advanced) = last.next(bound(state, maxerror), moment(now, error));
            last = next;
            let widen = advanced.carried.saturating_add(advanced.slack?);
            let reading = assess(state, status, maxerror, widen)
                .and_then(|bound| wall::reading(moment(now, error).wall, bound));
            if let Ok(reading) = reading {
                let actual = actual_at(now);
                let by = reading.earliest.0.saturating_sub(actual)
                    + actual.saturating_sub(reading.latest.0);
                if by > 0 {
                    missed.push((second, by));
                }
            }
        }
        assert_eq!(missed, Vec::new());
        Ok(())
    }

    #[test]
    fn every_reading_after_a_step_contains_actual_time() -> TestResult {
        let start = wall::wall_nanos();
        let time = std::sync::Arc::new(crate::ManualTime::new(start));
        if let Some(clock) = LinuxClock::detect_with(time.clone()) {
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
    fn a_clock_is_detected_when_the_kernel_is_synchronized() {
        let (state, status, maxerror) = read();
        let trusted = assess(state, status, maxerror, 0).is_ok();
        assert_eq!(LinuxClock::detect().is_some(), trusted);
    }

    #[test]
    fn a_step_of_the_system_clock_faults_a_detected_clock() {
        let time = std::sync::Arc::new(crate::ManualTime::new(wall::wall_nanos()));
        if let Some(clock) = LinuxClock::detect_with(time.clone()) {
            time.advance(Duration::from_millis(1));
            assert!(clock.now().is_ok());
            time.step(20_000_000);
            assert_eq!(clock.now(), Err(ClockFault::Jumped { by: 20_000_000 }));
            time.advance(Duration::from_millis(1));
            assert!(clock.now().is_ok());
        }
    }

    #[test]
    fn a_status_reads_the_kernel_without_disturbing_jump_detection() {
        let time = std::sync::Arc::new(crate::ManualTime::new(wall::wall_nanos()));
        if let Some(clock) = LinuxClock::detect_with(time.clone()) {
            time.step(20_000_000);
            let status = clock.status();
            assert!(status.width.is_some_and(|width| width > 0));
            assert_eq!((status.fault, status.faults.jumped), (None, 0));
            assert_eq!(clock.now(), Err(ClockFault::Jumped { by: 20_000_000 }));
            assert_eq!(clock.status().faults.jumped, 1);
        }
    }

    #[tokio::test]
    async fn a_detected_clock_reads_the_system_clock_and_waits_it_out() -> TestResult {
        if let Some(clock) = LinuxClock::detect() {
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
}
