use std::{sync::mpsc, thread, time::Duration};

use parking_lot::Mutex;

use crate::{
    ClockError, ClockFault, ClockStatus, HELD_POLL, Moment, NtpClock, POLL, Reading, TimeSource,
    Unchecked, refresher,
    wall::{self, Floor, Unfloored},
};

const OBSERVE_WITHIN: Duration = Duration::from_millis(500);

/// Its readings are raw: no floor of its own raises them.
pub(crate) trait Primary {
    type Sample: Copy;

    fn sample(&self) -> Self::Sample;
    fn read(&self, sample: Self::Sample, now: Moment) -> Result<Reading, ClockFault>;
    fn peek(&self, sample: Self::Sample, now: Moment) -> Peeked;
    fn widen(&self, sample: Self::Sample, over: Reading, now: Moment);
    fn observe(&self);
    fn ask_chrony(&self) -> Result<(), ClockError>;
    fn refresh_interval(&self) -> Duration;
}

pub(crate) struct Peeked {
    pub(crate) reading: Result<Reading, ClockFault>,
    pub(crate) carried: u64,
    pub(crate) chrony_unreachable: Option<Duration>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Judged {
    served: Result<Reading, ClockFault>,
    apart: Option<Reading>,
    unchecked: Option<Unchecked>,
}

fn judge(primary: Result<Reading, ClockFault>, reference: Result<Reading, ClockFault>) -> Judged {
    let served = |served| Judged {
        served,
        apart: None,
        unchecked: None,
    };
    let alone = |reading, unchecked| Judged {
        unchecked: Some(unchecked),
        ..served(Ok(reading))
    };
    match (primary, reference) {
        (Ok(primary), Ok(reference)) => {
            if primary.latest < reference.earliest || reference.latest < primary.earliest {
                Judged {
                    served: Ok(reference),
                    apart: Some(reference),
                    unchecked: None,
                }
            } else if reference.width() < primary.width() {
                served(Ok(reference))
            } else {
                served(Ok(primary))
            }
        }
        (Ok(reading), Err(fault)) => alone(reading, Unchecked::Ntp(fault)),
        (Err(fault), Ok(reading)) => alone(reading, Unchecked::Kernel(fault)),
        (Err(fault), Err(_)) => served(Err(fault)),
    }
}

#[derive(Clone, Copy, Debug, Default)]
struct State {
    floor: Floor,
    resets: u64,
}

impl State {
    // The count comes with the reading, so a reset never applies to a floor
    // raised by samples newer than it.
    fn follow(&mut self, resets: u64) {
        if self.resets != resets {
            *self = Self {
                floor: Floor::default(),
                resets,
            };
        }
    }
}

#[derive(Debug)]
pub(crate) struct CrossCheck<P, T> {
    primary: P,
    reference: NtpClock<T>,
    // Held while both clocks are read, so the floor is never newer than the
    // readings it's compared with.
    state: Mutex<State>,
    resync_due: Mutex<u64>,
}

impl<P: Primary, T: TimeSource> CrossCheck<P, T> {
    pub(crate) fn new(primary: P, reference: NtpClock<T>) -> Self {
        let due = after(reference.time().monotonic(), POLL);
        Self {
            primary,
            reference,
            state: Mutex::new(State::default()),
            resync_due: Mutex::new(due),
        }
    }

    // `state` is locked, so both clocks are read after every reading its floor
    // holds, and follows the reference's resets before it's compared.
    fn judged<R>(
        &self,
        state: &mut State,
        read: impl FnOnce(P::Sample, Moment) -> (Result<Reading, ClockFault>, R),
    ) -> (Judged, P::Sample, Moment, R) {
        let sample = self.primary.sample();
        let Unfloored {
            at,
            reading,
            resets,
        } = self.reference.unfloored();
        let (primary, rest) = read(sample, at);
        let judged = judge(primary, reading);
        state.follow(resets);
        (judged, sample, at, rest)
    }

    fn reading(&self) -> Result<Reading, ClockFault> {
        let mut state = self.state.lock();
        let (judged, sample, at, ()) =
            self.judged(&mut state, |sample, at| (self.primary.read(sample, at), ()));
        if let Some(over) = judged.apart {
            self.primary.widen(sample, over, at);
        }
        state.floor.hold(judged.served?)
    }

    pub(crate) fn status(&self) -> ClockStatus {
        let (reading, unchecked, carried, chrony_unreachable) = {
            let locked = self.state.lock();
            let mut state = *locked;
            let (judged, _, _, account) = self.judged(&mut state, |sample, at| {
                let peeked = self.primary.peek(sample, at);
                let account = (peeked.carried, peeked.chrony_unreachable);
                (peeked.reading, account)
            });
            let reading = judged.served.and_then(|served| state.floor.peek(served));
            // A reading the floor refuses isn't served, checked or not.
            let unchecked = reading.ok().and(judged.unchecked);
            (reading, unchecked, account.0, account.1)
        };
        let reference = self.reference.status();
        ClockStatus {
            carried: Some(carried),
            chrony_unreachable,
            width: reading.ok().map(Reading::width),
            fault: reading.err(),
            unchecked,
            ..reference
        }
    }

    fn claim_resync(&self) -> bool {
        let now = self.reference.time().monotonic();
        let mut due = self.resync_due.lock();
        if now < *due {
            return false;
        }
        *due = after(now, POLL);
        true
    }

    // Under `state`, so no reading takes a moment older than the one this
    // stores. `status` holds it only briefly, and a reading held up for longer
    // compares the clocks itself.
    fn refresh_primary(&self) -> Result<(), ClockError> {
        if let Some(_state) = self.state.try_lock_for(OBSERVE_WITHIN) {
            self.primary.observe();
        }
        self.primary.ask_chrony()
    }

    // A sync can take seconds, and a carried step is released only by reads of
    // chrony a second apart, so those go on beside it.
    pub(crate) fn refresh(&self) -> Result<(), ClockError> {
        let mut primary = self.refresh_primary();
        // Claimed after the read, so a slow one can't bring two syncs closer.
        if !self.claim_resync() {
            return primary;
        }
        let ntp = &self.reference;
        let reference = thread::scope(|scope| {
            let (done, syncing) = mpsc::channel::<()>();
            let sync = thread::Builder::new()
                .name("clock-ntp".to_owned())
                .spawn_scoped(scope, move || {
                    let _done = done;
                    ntp.resync()
                })?;
            while let Err(mpsc::RecvTimeoutError::Timeout) = syncing.recv_timeout(HELD_POLL) {
                if self.primary.refresh_interval() == HELD_POLL {
                    primary = self.refresh_primary();
                }
            }
            sync.join().unwrap_or_else(|panic| {
                Err(ClockError::Panicked {
                    what: "a sync",
                    message: refresher::panic_message(panic),
                })
            })
        });
        // chrony's next read is a tick after this one ends, which may be too
        // long after the last one made beside the sync.
        if self.primary.refresh_interval() == HELD_POLL {
            primary = self.refresh_primary();
        }
        reference.and(primary)
    }

    pub(crate) fn refresh_interval(&self) -> Duration {
        let now = self.reference.time().monotonic();
        let due = Duration::from_nanos(self.resync_due.lock().saturating_sub(now));
        self.primary.refresh_interval().min(due)
    }

    #[cfg(all(test, target_os = "linux"))]
    pub(crate) fn reference(&self) -> &NtpClock<T> {
        &self.reference
    }

    pub(crate) fn now(&self) -> Result<Reading, ClockFault> {
        self.reference.faults().record(self.reading())
    }
}

fn after(at: u64, span: Duration) -> u64 {
    at.saturating_add(wall::saturate(span.as_nanos()))
}

#[cfg(target_os = "linux")]
pub use linux::CrossCheckClock;

#[cfg(target_os = "linux")]
mod linux {
    use std::{future::Future, time::Duration};

    use super::CrossCheck;
    use crate::{
        Clock, ClockError, ClockFault, ClockStatus, LinuxClock, Nanos, NtpClock, OsTime, Reading,
        Servers, TimeSource, wall,
    };

    /// The Linux kernel's clock, checked at each reading against NTP.
    #[derive(Debug)]
    pub struct CrossCheckClock<T = OsTime>(CrossCheck<LinuxClock<T>, T>);

    impl CrossCheckClock {
        pub fn prime(servers: Servers) -> Result<Self, ClockError> {
            Self::prime_with(servers, OsTime)
        }
    }

    impl<T: TimeSource + Clone> CrossCheckClock<T> {
        pub fn prime_with(servers: Servers, time: T) -> Result<Self, ClockError> {
            Self::over(LinuxClock::prime_with(time.clone())?, servers, time)
        }
    }

    impl<T: TimeSource> CrossCheckClock<T> {
        #[cfg(test)]
        pub(crate) fn of(checked: CrossCheck<LinuxClock<T>, T>) -> Self {
            Self(checked)
        }

        pub(crate) fn over(
            primary: LinuxClock<T>,
            servers: Servers,
            time: T,
        ) -> Result<Self, ClockError> {
            let reference = NtpClock::prime_with(servers, time)?;
            Ok(Self(CrossCheck::new(primary, reference)))
        }

        pub fn status(&self) -> ClockStatus {
            self.0.status()
        }

        pub fn refresh(&self) -> Result<(), ClockError> {
            self.0.refresh()
        }

        pub fn refresh_interval(&self) -> Duration {
            self.0.refresh_interval()
        }
    }

    impl<T: TimeSource> Clock for CrossCheckClock<T> {
        fn now(&self) -> Result<Reading, ClockFault> {
            self.0.now()
        }

        fn wait(&self, until: Nanos) -> impl Future<Output = Result<(), ClockFault>> + Send {
            wall::wait(self, until)
        }
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use std::{
        net::{SocketAddr, UdpSocket},
        sync::{
            Arc,
            atomic::{AtomicUsize, Ordering},
        },
    };

    use proptest::prelude::*;

    use super::*;
    use crate::{
        Leap, ManualTime, Nanos, Servers,
        clock::span,
        wall::{Carry, LeapSecond, Sample, Taken},
    };

    type TestResult<T = ()> = Result<T, Box<dyn std::error::Error + Send + Sync>>;

    const MS: u64 = 1_000_000;
    const START: u64 = 1_766_000_000_000_000_000;

    #[derive(Debug)]
    struct Kernel {
        offset: i64,
        bound: u64,
        carry: Carry,
        fault: Option<ClockFault>,
        interval: Duration,
        // How long a read of chrony takes on the clock's time.
        read_takes: Option<(Arc<ManualTime>, Duration)>,
    }

    #[derive(Debug, Clone)]
    struct Fake {
        kernel: Arc<Mutex<Kernel>>,
        refreshes: Arc<AtomicUsize>,
        observed: Arc<AtomicUsize>,
    }

    impl Fake {
        fn new(offset: i64, bound: u64) -> Self {
            let kernel = Kernel {
                offset,
                bound,
                carry: Carry::default(),
                fault: None,
                interval: POLL,
                read_takes: None,
            };
            Self {
                kernel: Arc::new(Mutex::new(kernel)),
                refreshes: Arc::default(),
                observed: Arc::default(),
            }
        }

        fn set(&self, change: impl FnOnce(&mut Kernel)) {
            change(&mut self.kernel.lock());
        }

        fn carried(&self) -> u64 {
            self.kernel.lock().carry.steps()
        }
    }

    impl Primary for Fake {
        type Sample = u64;

        // The kernel's bound, as `maxerror` is.
        fn sample(&self) -> u64 {
            self.kernel.lock().bound
        }

        fn read(&self, _: u64, now: Moment) -> Result<Reading, ClockFault> {
            let kernel = self.kernel.lock();
            if let Some(fault) = kernel.fault {
                return Err(fault);
            }
            let middle = now.wall.saturating_add_signed(kernel.offset);
            wall::reading(middle, kernel.bound + kernel.carry.steps())
        }

        fn peek(&self, sample: u64, now: Moment) -> Peeked {
            Peeked {
                reading: self.read(sample, now),
                carried: self.carried(),
                chrony_unreachable: Some(Duration::from_secs(9)),
            }
        }

        fn widen(&self, bound: u64, over: Reading, now: Moment) {
            let mut kernel = self.kernel.lock();
            let middle = now.wall.saturating_add_signed(kernel.offset);
            kernel.carry = kernel.carry.covering(over, middle, bound, now.monotonic);
        }

        fn observe(&self) {
            self.observed.fetch_add(1, Ordering::SeqCst);
        }

        fn ask_chrony(&self) -> Result<(), ClockError> {
            self.refreshes.fetch_add(1, Ordering::SeqCst);
            if let Some((time, takes)) = &self.kernel.lock().read_takes {
                time.advance(*takes);
            }
            Ok(())
        }

        fn refresh_interval(&self) -> Duration {
            self.kernel.lock().interval
        }
    }

    struct Checked {
        clock: CrossCheck<Fake, Arc<ManualTime>>,
        kernel: Fake,
        time: Arc<ManualTime>,
    }

    fn checked_against(servers: Servers, kernel: Fake, bound: u64) -> Checked {
        let time = Arc::new(ManualTime::new(START));
        let sample = Sample { offset: 0, bound };
        let reference = NtpClock::holding(servers, sample, time.clone());
        Checked {
            clock: CrossCheck::new(kernel.clone(), reference),
            kernel,
            time,
        }
    }

    fn checked(offset: i64, bound: u64) -> Checked {
        checked_against(Servers::none(), Fake::new(offset, bound), 10 * MS)
    }

    fn around(middle: u64, bound: u64) -> Reading {
        span(middle - bound, middle + bound)
    }

    #[test]
    fn the_narrower_of_two_overlapping_readings_is_served() -> TestResult {
        let narrow = checked(2_000_000, MS);
        assert_eq!(narrow.clock.now()?, around(START + 2 * MS, MS));
        assert_eq!(narrow.kernel.carried(), 0);
        let wide = checked(2_000_000, 20 * MS);
        assert_eq!(wide.clock.now()?, around(START, 10 * MS));
        assert_eq!(wide.kernel.carried(), 0);
        let even = checked(2_000_000, 10 * MS);
        assert_eq!(even.clock.now()?, around(START + 2 * MS, 10 * MS));
        Ok(())
    }

    #[test]
    fn a_disagreement_widens_the_primary_over_all_of_the_references_reading() -> TestResult {
        for offset in [50_000_000, -50_000_000] {
            let checked = checked(offset, MS);
            assert_eq!(checked.clock.now()?, around(START, 10 * MS));
            assert_eq!(checked.kernel.carried(), 61 * MS);
            let now = checked.time.moment();
            let widened = checked.kernel.read(0, now)?;
            assert!(widened.earliest.0 <= START - 10 * MS && START + 10 * MS <= widened.latest.0);
            assert_eq!(checked.clock.now()?, around(START, 10 * MS));
            assert_eq!(checked.kernel.carried(), 61 * MS);
        }
        Ok(())
    }

    #[test]
    fn a_widening_holds_when_chrony_shrinks_its_bound_before_measuring() -> TestResult {
        for ahead in [50_000_000, -50_000_000_i64] {
            let checked = checked(ahead, 19 * MS);
            checked.clock.now()?;
            checked.kernel.set(|kernel| kernel.bound = MS);
            checked.clock.now()?;
            // The reference faults once its bound passes 1 s.
            checked.time.advance(Duration::from_secs(10_000));
            let actual = Nanos(START + 10_000_000 * MS);
            let reading = checked.clock.now()?;
            assert!(
                reading.earliest <= actual && actual <= reading.latest,
                "{ahead}: {reading:?} misses {actual:?}, {:?}",
                checked.clock.status().unchecked,
            );
        }
        Ok(())
    }

    #[test]
    fn a_widening_holds_while_chrony_slews_out_an_earlier_correction() -> TestResult {
        // A 65 ms step chrony hasn't measured, on a clock with 15 ms of an
        // earlier correction still to slew, inside its 19 ms bound.
        for sign in [1, -1] {
            let checked = checked(sign * 50_000_000, 19 * MS);
            checked.clock.now()?;
            checked
                .kernel
                .set(|kernel| (kernel.offset, kernel.bound) = (sign * 65_000_000, MS));
            checked.clock.now()?;
            checked.time.advance(Duration::from_secs(10_000));
            let actual = Nanos(START + 10_000_000 * MS);
            let reading = checked.clock.now()?;
            assert!(
                reading.earliest <= actual && actual <= reading.latest,
                "{sign}: {reading:?} misses {actual:?}, {:?}",
                checked.clock.status().unchecked,
            );
        }
        Ok(())
    }

    #[test]
    fn readings_that_touch_agree() {
        let judged = judge(Ok(span(30, 40)), Ok(span(10, 30)));
        assert_eq!(judged.apart, None);
        let judged = judge(Ok(span(10, 30)), Ok(span(30, 40)));
        assert_eq!(judged.apart, None);
        let below = judge(Ok(span(31, 40)), Ok(span(10, 30)));
        assert_eq!(
            (below.served, below.apart),
            (Ok(span(10, 30)), Some(span(10, 30)))
        );
        let above = judge(Ok(span(10, 29)), Ok(span(30, 40)));
        assert_eq!(
            (above.served, above.apart),
            (Ok(span(30, 40)), Some(span(30, 40)))
        );
    }

    #[test]
    fn a_disagreement_past_the_largest_bound_leaves_the_reference() -> TestResult {
        let checked = checked(2_000_000_000, MS);
        assert_eq!(checked.clock.now()?, around(START, 10 * MS));
        assert_eq!(checked.clock.now()?, around(START, 10 * MS));
        Ok(())
    }

    #[test]
    fn a_fault_of_one_clock_leaves_the_other() -> TestResult {
        let primary = checked(0, MS);
        primary
            .kernel
            .set(|kernel| kernel.fault = Some(ClockFault::Unsynchronized));
        assert_eq!(primary.clock.now()?, around(START, 10 * MS));
        assert_eq!(
            primary.clock.status().unchecked,
            Some(Unchecked::Kernel(ClockFault::Unsynchronized))
        );
        let reference = checked_against(Servers::none(), Fake::new(0, MS), 2_000 * MS);
        assert_eq!(reference.clock.now()?, around(START, MS));
        let status = reference.clock.status();
        assert_eq!(
            status.unchecked,
            Some(Unchecked::Ntp(ClockFault::Unsynchronized))
        );
        assert_eq!((status.fault, status.faults.unsynchronized), (None, 0));
        Ok(())
    }

    #[test]
    fn both_clocks_faulting_faults_with_the_primarys_fault() {
        let checked = checked_against(Servers::none(), Fake::new(0, MS), 2_000 * MS);
        let fault = ClockFault::Jumped { by: 5 };
        checked.kernel.set(|kernel| kernel.fault = Some(fault));
        assert_eq!(checked.clock.now(), Err(fault));
        let status = checked.clock.status();
        assert_eq!((status.width, status.fault), (None, Some(fault)));
        assert_eq!(status.unchecked, None);
        assert_eq!(status.faults.jumped, 1);
    }

    #[test]
    fn earliest_never_falls_across_a_switch() -> TestResult {
        let checked = checked(0, MS);
        let first = checked.clock.now()?;
        checked
            .kernel
            .set(|kernel| kernel.fault = Some(ClockFault::Unsynchronized));
        let wider = checked.clock.now()?;
        assert_eq!(wider.earliest, first.earliest);
        assert_eq!(wider.latest, Nanos(START + 10 * MS));
        checked.kernel.set(|kernel| kernel.fault = None);
        assert_eq!(checked.clock.now()?, first);
        Ok(())
    }

    #[test]
    fn a_reading_short_of_the_floor_faults_until_it_catches_up() -> TestResult {
        let checked = checked(5_000_000, MS);
        assert_eq!(checked.clock.now()?, around(START + 5 * MS, MS));
        checked.kernel.set(|kernel| kernel.offset = -8_000_000);
        let regressed = Err(ClockFault::Regressed { by: 13 * MS });
        assert_eq!(checked.clock.now(), regressed);
        assert_eq!(checked.clock.status().fault, regressed.err());
        assert_eq!(checked.clock.status().unchecked, None);
        assert_eq!(checked.clock.status().faults.regressed, 1);
        checked.time.advance(Duration::from_millis(20));
        assert!(checked.clock.now().is_ok());
        Ok(())
    }

    #[test]
    fn a_reading_the_floor_refuses_isnt_served_unchecked() -> TestResult {
        let checked = checked_against(Servers::none(), Fake::new(5_000_000, MS), 2_000 * MS);
        assert!(checked.clock.now().is_ok());
        assert!(checked.clock.status().unchecked.is_some());
        checked.kernel.set(|kernel| kernel.offset = -8_000_000);
        let status = checked.clock.status();
        assert!(matches!(status.fault, Some(ClockFault::Regressed { .. })));
        assert_eq!(status.unchecked, None);
        Ok(())
    }

    #[test]
    fn a_status_neither_widens_the_primary_nor_raises_the_floor() -> TestResult {
        let checked = checked(50_000_000, MS);
        let status = checked.clock.status();
        assert_eq!((status.width, status.carried), (Some(20 * MS), Some(0)));
        let none = self::checked(5_000_000, MS);
        assert_eq!(none.clock.status().width, Some(2 * MS));
        none.kernel.set(|kernel| kernel.offset = -5_000_000);
        assert!(none.clock.now().is_ok());
        Ok(())
    }

    #[test]
    fn a_leap_that_resets_the_references_floor_resets_the_checks() -> TestResult {
        const SECOND: u64 = wall::SECOND;
        for (offset, reset) in [(-1_000_000_000, true), (0, false)] {
            let checked = checked(0, MS);
            let month_end = START + 6 * SECOND;
            let announced = LeapSecond::of_kinds(month_end, &[Leap::Insert]);
            let sampled = checked.clock.reference.sampled();
            let take = |offset, leap| {
                let at = checked.time.moment();
                let sample = Sample {
                    offset,
                    bound: 10 * MS,
                };
                sampled.take(Taken { sample, at }, leap)
            };
            checked.time.advance(Duration::from_millis(4_900));
            take(0, announced)?;
            assert!(checked.clock.now().is_ok());
            // The reference faults in the month's last second, so the kernel's
            // reading raises the floor past the second Unix time repeats.
            checked.time.advance(Duration::from_millis(1_000));
            assert_eq!(checked.clock.now()?, around(START + 5_900 * MS, MS));
            checked
                .kernel
                .set(|kernel| kernel.fault = Some(ClockFault::Unsynchronized));
            checked.time.advance(Duration::from_millis(500));
            take(offset, None)?;
            let unix = (START + 6_400 * MS).saturating_add_signed(offset);
            assert_eq!(checked.clock.now()?, around(unix, 10 * MS), "{offset}");
            assert_eq!(checked.clock.state.lock().resets, u64::from(reset));
        }
        Ok(())
    }

    #[test]
    fn a_refresh_reads_chrony_each_time_and_syncs_once_a_poll() -> TestResult {
        let checked = checked(0, MS);
        let syncs = || checked.clock.status().failed_syncs;
        let pass = |millis| checked.time.advance(Duration::from_millis(millis));
        checked.clock.refresh()?;
        pass(63_999);
        checked.clock.refresh()?;
        assert_eq!(syncs(), 0);
        pass(1);
        assert!(checked.clock.refresh().is_err());
        assert_eq!(syncs(), 1);
        checked.kernel.set(|kernel| kernel.interval = HELD_POLL);
        assert_eq!(checked.clock.refresh_interval(), HELD_POLL);
        for _ in 0..63 {
            pass(1_000);
            checked.clock.refresh()?;
        }
        assert_eq!(syncs(), 1);
        // A sync that comes late puts the next a whole poll after it.
        pass(6_000);
        assert!(checked.clock.refresh().is_err());
        assert_eq!(syncs(), 2);
        pass(63_999);
        checked.clock.refresh()?;
        assert_eq!(syncs(), 2);
        // Each sync that finds the step held ends with one more read.
        assert_eq!(checked.kernel.refreshes.load(Ordering::SeqCst), 69);
        Ok(())
    }

    #[test]
    fn a_slow_read_of_chrony_doesnt_bring_the_next_sync_closer() -> TestResult {
        let checked = checked(0, MS);
        let syncs = || checked.clock.status().failed_syncs;
        let slow = (checked.time.clone(), Duration::from_secs(2));
        checked.kernel.set(|kernel| kernel.read_takes = Some(slow));
        checked.time.advance(POLL);
        assert!(checked.clock.refresh().is_err());
        checked.kernel.set(|kernel| kernel.read_takes = None);
        checked.time.advance(POLL - Duration::from_secs(2));
        checked.clock.refresh()?;
        assert_eq!(syncs(), 1);
        checked.time.advance(Duration::from_secs(2));
        assert!(checked.clock.refresh().is_err());
        assert_eq!(syncs(), 2);
        Ok(())
    }

    #[test]
    fn the_interval_ends_when_the_next_sync_is_due() {
        let checked = checked(0, MS);
        assert_eq!(checked.clock.refresh_interval(), POLL);
        checked.time.advance(Duration::from_secs(30));
        assert_eq!(checked.clock.refresh_interval(), Duration::from_secs(34));
        checked.kernel.set(|kernel| kernel.interval = HELD_POLL);
        assert_eq!(checked.clock.refresh_interval(), HELD_POLL);
        checked.time.advance(Duration::from_millis(33_500));
        assert_eq!(checked.clock.refresh_interval(), Duration::from_millis(500));
    }

    fn reads_beside_a_sync(interval: Duration, sync: Duration) -> TestResult<usize> {
        let silent = UdpSocket::bind("127.0.0.1:0")?;
        let servers = Servers::new([silent.local_addr()?]).answering_within(sync);
        let kernel = Fake::new(0, MS);
        kernel.set(|kernel| kernel.interval = interval);
        let checked = checked_against(servers, kernel, 10 * MS);
        checked.time.advance(POLL);
        assert!(checked.clock.refresh().is_err());
        Ok(checked.kernel.refreshes.load(Ordering::SeqCst))
    }

    #[test]
    fn chrony_is_read_each_second_while_a_slow_sync_runs() -> TestResult {
        // Before the sync, a second and two into it, and after it.
        assert!(reads_beside_a_sync(HELD_POLL, Duration::from_millis(2_500))? >= 4);
        Ok(())
    }

    #[test]
    fn chrony_is_read_once_beside_a_slow_sync_with_no_step_held() -> TestResult {
        assert_eq!(reads_beside_a_sync(POLL, Duration::from_millis(1_500))?, 1);
        Ok(())
    }

    #[test]
    fn a_refresh_beside_a_status_still_compares_the_clocks() -> TestResult {
        let Checked { clock, kernel, .. } = checked(0, MS);
        let status = clock.state.lock();
        thread::scope(|scope| {
            let refresh = scope.spawn(|| clock.refresh());
            thread::sleep(Duration::from_millis(10));
            drop(status);
            refresh.join()
        })
        .map_err(|_| "the refresh panicked")??;
        assert_eq!(kernel.observed.load(Ordering::SeqCst), 1);
        Ok(())
    }

    pub(crate) fn server(before_reply: impl Fn() + Send + 'static) -> TestResult<SocketAddr> {
        let socket = UdpSocket::bind("127.0.0.1:0")?;
        let address = socket.local_addr()?;
        thread::spawn(move || {
            let mut request = [0; 48];
            while let Ok((_, client)) = socket.recv_from(&mut request) {
                let mut reply = [0; 48];
                reply[0] = 0x24;
                reply[1] = 2;
                reply[3] = (-20i8).to_be_bytes()[0];
                let sent = &request[40..48];
                reply[24..32].copy_from_slice(sent);
                reply[32..40].copy_from_slice(sent);
                reply[40..48].copy_from_slice(sent);
                before_reply();
                if socket.send_to(&reply, client).is_err() {
                    return;
                }
            }
        });
        Ok(address)
    }

    #[test]
    fn a_sync_that_faults_is_counted() -> TestResult {
        let addresses = [server(|| {})?, server(|| {})?, server(|| {})?];
        let servers = Servers::new(addresses).answering_within(Duration::from_secs(4));
        let time = Arc::new(ManualTime::new(START));
        let sample = Sample {
            offset: 50 * wall::SECOND as i64,
            bound: 10 * MS,
        };
        let reference = NtpClock::holding(servers, sample, time.clone());
        let clock = CrossCheck::new(Fake::new(0, MS), reference);
        time.advance(POLL);
        assert!(matches!(
            clock.refresh(),
            Err(ClockError::Fault(ClockFault::Drifted))
        ));
        assert_eq!(clock.status().faults.drifted, 1);
        Ok(())
    }

    #[test]
    fn a_status_carries_both_clocks_accounts() {
        let checked = checked(0, MS);
        let status = checked.clock.status();
        assert_eq!(status.unchecked, None);
        assert_eq!(status.since_sample, Some(Duration::ZERO));
        assert_eq!(status.failed_syncs, 0);
        assert!(status.drift.is_some() && status.last_sync.is_some());
        assert_eq!(status.chrony_unreachable, Some(Duration::from_secs(9)));
        assert_eq!(status.carried, Some(0));
    }

    fn reads() -> impl Strategy<Value = Vec<(i64, u64, u64)>> {
        let read = (-100_000_000i64..100_000_000, 0..50_000_000u64, 0..2_000u64);
        proptest::collection::vec(read, 1..20)
    }

    fn slewing() -> impl Strategy<Value = (u64, i64)> {
        (0..50_000_000i64).prop_flat_map(|bound| (Just(bound.unsigned_abs()), -bound..=bound))
    }

    proptest! {
        #[test]
        fn a_widened_reading_covers_the_references_whatever_bound_follows(
            reads in proptest::collection::vec(
                (-100_000_000i64..100_000_000, 0..50_000_000u64, 0..50_000_000u64),
                1..20,
            ),
        ) {
            let checked = checked(0, 0);
            let reference = around(START, 10 * MS);
            let apart = |kernel: Reading| {
                kernel.latest < reference.earliest || reference.latest < kernel.earliest
            };
            let read = || checked.kernel.read(0, checked.time.moment());
            for (offset, bound, later) in reads {
                checked.kernel.set(|kernel| (kernel.offset, kernel.bound) = (offset, bound));
                let disagreed = read().is_ok_and(apart);
                let carried = checked.kernel.carried();
                // A wrong kernel reading may have raised the floor past this one.
                let _ = checked.clock.now();
                prop_assert!(checked.kernel.carried() >= carried);
                checked.kernel.set(|kernel| kernel.bound = later);
                if disagreed {
                    let covers = read().is_ok_and(|kernel| {
                        kernel.earliest <= reference.earliest && reference.latest <= kernel.latest
                    });
                    prop_assert!(covers, "{offset} {bound} {later}");
                }
            }
        }

        // A step chrony hasn't measured, and an error inside its bound that it
        // goes on slewing out while the bound shrinks or grows.
        #[test]
        fn a_slew_within_the_bound_never_takes_a_widened_reading_off_actual_time(
            past in 1..500_000_000i64,
            ahead in any::<bool>(),
            (bound, error) in slewing(),
            slews in proptest::collection::vec(slewing(), 1..10),
        ) {
            // Large enough to part the two readings.
            let step = past + 2 * bound.cast_signed() + 10 * MS.cast_signed();
            let step = if ahead { step } else { -step };
            let checked = checked(step + error, bound);
            let holds = |actual: u64| {
                let reading = checked.clock.now();
                reading.is_ok_and(|r| r.earliest.0 <= actual && actual <= r.latest.0)
            };
            prop_assert!(holds(START));
            prop_assert!(checked.kernel.carried() > 0);
            let mut left = (bound, error);
            for (bound, error) in slews {
                left = (bound, error);
                checked.kernel.set(|kernel| (kernel.offset, kernel.bound) = (step + error, bound));
                prop_assert!(holds(START), "{step} {bound} {error}");
                let kernel = checked.kernel.read(0, checked.time.moment());
                let kernel = kernel.is_ok_and(|r| r.earliest.0 <= START && START <= r.latest.0);
                prop_assert!(kernel, "{step} {bound} {error}");
            }
            checked.time.advance(Duration::from_secs(10_000));
            prop_assert!(holds(START + 10_000_000 * MS), "{step} {left:?}");
            prop_assert!(matches!(checked.clock.status().unchecked, Some(Unchecked::Ntp(_))));
        }

        // The reference holds actual time, the system clock here.
        #[test]
        fn an_honest_kernel_always_reads_and_a_wrong_one_misses_by_the_references_width(
            reads in reads(),
            honest in any::<bool>(),
        ) {
            let checked = checked(0, 0);
            let mut floor = Nanos(0);
            let mut actual = START;
            for (offset, bound, millis) in reads {
                let bound = if honest { bound.max(offset.unsigned_abs()) } else { bound };
                checked.time.advance(Duration::from_millis(millis));
                actual += millis * MS;
                checked.kernel.set(|kernel| (kernel.offset, kernel.bound) = (offset, bound));
                let width = checked.clock.reference.unfloored().reading.map(Reading::width);
                let width = width.map_err(|fault| TestCaseError::fail(fault.to_string()))?;
                match checked.clock.now() {
                    Ok(reading) => {
                        let miss = if honest { 0 } else { width };
                        prop_assert!(reading.earliest.0 <= actual + miss, "{reading:?} {actual}");
                        prop_assert!(actual <= reading.latest.0 + miss, "{reading:?} {actual}");
                        prop_assert!(reading.earliest >= floor);
                        floor = reading.earliest;
                    }
                    Err(fault) => prop_assert!(!honest, "{fault}"),
                }
            }
        }
    }
}

#[cfg(kani)]
mod verification {
    use super::*;
    use crate::{Nanos, wall::Carry};

    fn any() -> Result<Reading, ClockFault> {
        if kani::any() {
            let (earliest, latest): (u64, u64) = (kani::any(), kani::any());
            kani::assume(earliest <= latest);
            Ok(Reading {
                earliest: Nanos(earliest),
                latest: Nanos(latest),
            })
        } else if kani::any() {
            Err(ClockFault::Drifted)
        } else {
            Err(ClockFault::Unsynchronized)
        }
    }

    // The model CrossCheck.lean is proved over.
    fn model(
        primary: Result<Reading, ClockFault>,
        reference: Result<Reading, ClockFault>,
    ) -> (Result<Reading, ClockFault>, Option<Reading>) {
        match (primary, reference) {
            (Ok(p), Ok(r)) => {
                let (pe, pl) = (i128::from(p.earliest.0), i128::from(p.latest.0));
                let (re, rl) = (i128::from(r.earliest.0), i128::from(r.latest.0));
                if pl < re || rl < pe {
                    (reference, reference.ok())
                } else if rl - re < pl - pe {
                    (reference, None)
                } else {
                    (primary, None)
                }
            }
            (Ok(_), Err(_)) => (primary, None),
            (Err(_), Ok(_)) => (reference, None),
            (Err(_), Err(_)) => (primary, None),
        }
    }

    #[kani::proof]
    fn judge_matches_the_model() {
        let (primary, reference) = (any(), any());
        let judged = judge(primary, reference);
        let (served, apart) = model(primary, reference);
        assert_eq!(judged.served, served);
        assert_eq!(judged.apart, apart);
        let unchecked = match (primary, reference) {
            (Ok(_), Err(fault)) => Some(Unchecked::Ntp(fault)),
            (Err(fault), Ok(_)) => Some(Unchecked::Kernel(fault)),
            _ => None,
        };
        assert_eq!(judged.unchecked, unchecked);
        assert!(judged.apart.is_none() || judged.served == reference);
    }

    #[kani::proof]
    fn a_covering_carry_matches_the_model() {
        let Ok(over) = any() else { return };
        let (wall, held, margin): (u64, u64, u64) = (kani::any(), kani::any(), kani::any());
        let carry = Carry::default().next(held, kani::any());
        let covering = carry.covering(over, wall, margin, kani::any());
        let reach = (i128::from(over.latest.0) - i128::from(wall))
            .max(i128::from(wall) - i128::from(over.earliest.0))
            .max(0)
            + i128::from(margin);
        let reach = reach.min(i128::from(u64::MAX));
        assert_eq!(i128::from(covering.steps()), i128::from(held).max(reach));
    }

    // `CrossCheck.widened_holds_actual_time`: the system clock is a step and
    // an error within the kernel's bound off actual time, then what's left of
    // the step and another such error, with NTP faulted.
    #[kani::proof]
    #[kani::solver(kissat)]
    fn a_widened_reading_holds_actual_time_while_chrony_slews() {
        // Bytes of nanoseconds keep the solver quick. The model harness takes
        // the carry over all of `u64`.
        fn some() -> i64 {
            i64::from(kani::any::<i8>())
        }
        fn within(bound: u64) -> i64 {
            let ns = some();
            kani::assume(ns.unsigned_abs() <= bound);
            ns
        }
        fn size() -> u64 {
            u64::from(kani::any::<u8>())
        }
        let actual: u64 = 1 << 12;
        let (step, maxerror, uncertainty) = (some(), size(), size());
        let wall = actual.wrapping_add_signed(step + within(maxerror) + within(uncertainty));
        let (below, above) = (size(), size());
        let over = Reading {
            earliest: Nanos(actual - below),
            latest: Nanos(actual + above),
        };
        let margin = maxerror + uncertainty;
        let carry = Carry::default().covering(over, wall, margin, kani::any());

        // chrony only takes the step out.
        let left = within(step.unsigned_abs());
        let (maxerror, uncertainty) = (size(), size());
        let wall = actual.wrapping_add_signed(left + within(maxerror) + within(uncertainty));
        let bound = maxerror + uncertainty + carry.steps();
        if let Ok(kernel) = wall::reading(wall, bound) {
            let served = judge(Ok(kernel), Err(ClockFault::Drifted)).served;
            assert!(served == Ok(kernel));
            assert!(kernel.earliest.0 <= actual && actual <= kernel.latest.0);
        }
    }
}
