#[cfg(target_os = "linux")]
type TestResult<T = ()> = Result<T, Box<dyn std::error::Error + Send + Sync>>;

#[cfg(target_os = "linux")]
#[test]
#[ignore = "needs chrony synced"]
fn a_synced_kernel_gives_a_linux_clock() -> TestResult {
    use std::time::{SystemTime, UNIX_EPOCH};

    use bounded_clock::Clock;
    use bounded_clock::{LinuxClock, SystemClock};

    let wall = || -> TestResult<u64> {
        let since = SystemTime::now().duration_since(UNIX_EPOCH)?;
        Ok(u64::try_from(since.as_nanos())?)
    };
    let clock = LinuxClock::detect().ok_or("chrony hasn't synced the kernel")?;
    let (before, now, after) = (wall()?, clock.now()?, wall()?);
    assert!(now.earliest.0 <= after && before <= now.latest.0);
    let status = clock.status();
    println!("kernel bound: ±{} µs", now.width() / 2_000);
    println!("{status:?}");
    let system = SystemClock::detect(bounded_clock::Servers::new(Vec::<String>::new()))?;
    assert!(matches!(system, SystemClock::Linux(_)));
    Ok(())
}
