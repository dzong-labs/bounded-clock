use std::{any::Any, sync::Arc, time::Duration};

use tokio::{
    task::{self, JoinHandle},
    time::{self, Instant},
};

use crate::{ClockError, NtpClock, SystemClock, TimeSource};

pub const POLL: Duration = Duration::from_secs(64);

pub const HELD_POLL: Duration = Duration::from_secs(1);

pub trait Refresh: Send + Sync + 'static {
    fn refresh(&self) -> Result<(), ClockError>;

    fn refresh_interval(&self) -> Duration {
        POLL
    }
}

impl<T: TimeSource + 'static> Refresh for NtpClock<T> {
    fn refresh(&self) -> Result<(), ClockError> {
        self.resync()
    }
}

#[cfg(target_os = "linux")]
impl<T: TimeSource + 'static> Refresh for crate::LinuxClock<T> {
    fn refresh(&self) -> Result<(), ClockError> {
        crate::LinuxClock::refresh(self)
    }

    fn refresh_interval(&self) -> Duration {
        crate::LinuxClock::refresh_interval(self)
    }
}

#[cfg(target_os = "linux")]
impl<T: TimeSource + 'static> Refresh for crate::CrossCheckClock<T> {
    fn refresh(&self) -> Result<(), ClockError> {
        crate::CrossCheckClock::refresh(self)
    }

    fn refresh_interval(&self) -> Duration {
        crate::CrossCheckClock::refresh_interval(self)
    }
}

impl Refresh for SystemClock {
    fn refresh(&self) -> Result<(), ClockError> {
        SystemClock::refresh(self)
    }

    fn refresh_interval(&self) -> Duration {
        SystemClock::refresh_interval(self)
    }
}

pub fn refresher<C: Refresh>(
    clock: Arc<C>,
    report: impl Fn(Result<(), ClockError>) + Send + 'static,
) -> JoinHandle<()> {
    tokio::spawn(async move {
        let mut next = Instant::now() + POLL;
        loop {
            time::sleep_until(next).await;
            let refreshing = clock.clone();
            let refreshed = task::spawn_blocking(move || {
                let refreshed = refreshing.refresh();
                (refreshed, refreshing.refresh_interval())
            })
            .await;
            let (refreshed, interval) =
                refreshed.unwrap_or_else(|failed| (Err(panicked(failed)), POLL));
            // From the refresh's end, so no tick comes before a clock is due.
            let ended = Instant::now();
            next = ended.checked_add(interval.max(HELD_POLL)).unwrap_or(ended);
            report(refreshed);
        }
    })
}

fn panicked(failed: task::JoinError) -> ClockError {
    let message = match failed.try_into_panic() {
        Ok(panic) => panic_message(panic),
        Err(failed) => failed.to_string(),
    };
    ClockError::Panicked {
        what: "a refresh",
        message,
    }
}

pub(crate) fn panic_message(panic: Box<dyn Any + Send>) -> String {
    match panic.downcast::<&str>() {
        Ok(text) => (*text).to_owned(),
        Err(panic) => panic
            .downcast::<String>()
            .map_or_else(|_| "no message".to_owned(), |text| *text),
    }
}

#[cfg(test)]
mod tests {
    use std::sync::mpsc;

    use parking_lot::Mutex;

    use super::*;

    type TestResult<T = ()> = Result<T, Box<dyn std::error::Error + Send + Sync>>;

    #[derive(Default)]
    struct Counting(Mutex<u32>);

    impl Refresh for Counting {
        fn refresh(&self) -> Result<(), ClockError> {
            let mut count = self.0.lock();
            *count += 1;
            if count.is_multiple_of(2) {
                return Err(ClockError::NoServers);
            }
            Ok(())
        }
    }

    #[tokio::test(start_paused = true)]
    async fn a_clock_is_refreshed_every_poll_and_through_failures() {
        let clock = Arc::new(Counting::default());
        let results = Arc::new(Mutex::new(Vec::new()));
        let seen = results.clone();
        let task = refresher(clock.clone(), move |result| {
            seen.lock().push(result.is_ok());
        });
        let refreshes = || *clock.0.lock();
        time::sleep(POLL - Duration::from_secs(1)).await;
        assert_eq!(refreshes(), 0);
        time::sleep(Duration::from_secs(2)).await;
        assert_eq!(refreshes(), 1);
        time::sleep(2 * POLL).await;
        assert_eq!(refreshes(), 3);
        assert_eq!(*results.lock(), vec![true, false, true]);
        task.abort();
    }

    #[derive(Default)]
    struct Panicking(Mutex<u32>);

    impl Refresh for Panicking {
        #[expect(
            clippy::panic,
            reason = "the refresher must survive a refresh that panics"
        )]
        fn refresh(&self) -> Result<(), ClockError> {
            let mut count = self.0.lock();
            *count += 1;
            if *count == 1 {
                drop(count);
                panic!("the first refresh");
            }
            Ok(())
        }
    }

    #[tokio::test(start_paused = true)]
    async fn a_refresh_that_panics_is_reported_and_the_next_still_comes() {
        let results = Arc::new(Mutex::new(Vec::new()));
        let seen = results.clone();
        let task = refresher(Arc::new(Panicking::default()), move |result| {
            seen.lock().push(result.map_err(|error| error.to_string()));
        });
        time::sleep(2 * POLL + Duration::from_secs(1)).await;
        assert_eq!(
            *results.lock(),
            vec![
                Err("a refresh panicked: the first refresh".to_owned()),
                Ok(())
            ]
        );
        task.abort();
    }

    #[tokio::test]
    #[expect(clippy::panic, reason = "a panic's message is what is under test")]
    async fn a_panic_without_a_message_is_still_reported() -> TestResult {
        let failed = task::spawn_blocking(|| std::panic::panic_any(7))
            .await
            .err()
            .ok_or("the task returned")?;
        assert!(
            matches!(panicked(failed), ClockError::Panicked { message, .. } if message == "no message")
        );
        let formatted = task::spawn_blocking(|| panic!("{}", 7))
            .await
            .err()
            .ok_or("the task returned")?;
        assert!(
            matches!(panicked(formatted), ClockError::Panicked { message, .. } if message == "7")
        );
        Ok(())
    }

    struct Holding(Mutex<u32>);

    impl Refresh for Holding {
        fn refresh(&self) -> Result<(), ClockError> {
            *self.0.lock() += 1;
            Ok(())
        }

        fn refresh_interval(&self) -> Duration {
            if *self.0.lock() < 3 { HELD_POLL } else { POLL }
        }
    }

    #[tokio::test(start_paused = true)]
    async fn a_clock_is_refreshed_as_often_as_it_asks() {
        let clock = Arc::new(Holding(Mutex::new(0)));
        let task = refresher(clock.clone(), |_| {});
        time::sleep(POLL + 2 * HELD_POLL + Duration::from_millis(500)).await;
        assert_eq!(*clock.0.lock(), 3);
        time::sleep(POLL - Duration::from_secs(1)).await;
        assert_eq!(*clock.0.lock(), 3);
        time::sleep(Duration::from_secs(1)).await;
        assert_eq!(*clock.0.lock(), 4);
        task.abort();
    }

    struct Slow {
        refreshes: Mutex<u32>,
        release: Mutex<mpsc::Receiver<()>>,
    }

    impl Refresh for Slow {
        fn refresh(&self) -> Result<(), ClockError> {
            *self.refreshes.lock() += 1;
            let _ = self.release.lock().recv();
            Ok(())
        }
    }

    #[tokio::test(start_paused = true)]
    async fn the_next_refresh_is_timed_from_the_end_of_the_last() {
        let (release, released) = mpsc::channel();
        let clock = Arc::new(Slow {
            refreshes: Mutex::new(0),
            release: Mutex::new(released),
        });
        let task = refresher(clock.clone(), |_| {});
        let refreshes = || *clock.refreshes.lock();
        time::sleep(POLL).await;
        while refreshes() == 0 {
            task::yield_now().await;
        }
        time::advance(Duration::from_secs(10)).await;
        drop(release);
        time::sleep(POLL - Duration::from_secs(1)).await;
        assert_eq!(refreshes(), 1);
        time::sleep(Duration::from_secs(2)).await;
        assert_eq!(refreshes(), 2);
        task.abort();
    }

    #[test]
    fn the_poll_is_64_seconds_and_a_second_while_a_step_is_held() {
        assert_eq!(POLL, Duration::from_secs(64));
        assert_eq!(HELD_POLL, Duration::from_secs(1));
    }
}
