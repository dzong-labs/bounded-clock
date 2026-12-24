#[cfg(target_os = "linux")]
type TestResult<T = ()> = Result<T, Box<dyn std::error::Error + Send + Sync>>;

#[cfg(target_os = "linux")]
fn wall() -> TestResult<u64> {
    use std::time::{SystemTime, UNIX_EPOCH};

    let since = SystemTime::now().duration_since(UNIX_EPOCH)?;
    Ok(u64::try_from(since.as_nanos())?)
}

#[cfg(target_os = "linux")]
#[test]
#[ignore = "needs chrony synced"]
fn a_synced_kernel_gives_a_linux_clock() -> TestResult {
    use bounded_clock::Clock;
    use bounded_clock::{LinuxClock, Mode, SystemClock};

    let clock = LinuxClock::detect()?;
    let (before, now, after) = (wall()?, clock.now()?, wall()?);
    assert!(now.earliest.0 <= after && before <= now.latest.0);
    let status = clock.status();
    println!("kernel bound: ±{} µs", now.width() / 2_000);
    println!("{status:?}");
    clock.refresh()?;
    let system = SystemClock::detect(Mode::Chrony { fallback: None })?;
    assert!(matches!(system, SystemClock::Linux(_)));
    Ok(())
}

#[cfg(target_os = "linux")]
#[test]
#[ignore = "needs chrony synced and the public NTS servers"]
fn a_synced_kernel_checked_against_nts_reads_actual_time() -> TestResult {
    use bounded_clock::{Clock, Mode, Servers, SystemClock};

    let servers = Servers::nts([
        "time.cloudflare.com",
        "nts.netnod.se",
        "ptbtime1.ptb.de",
        "nts.time.nl",
    ])?;
    let system = SystemClock::detect(Mode::CrossCheck(servers))?;
    assert!(matches!(system, SystemClock::CrossCheck(_)));
    let (before, now, after) = (wall()?, system.now()?, wall()?);
    assert!(now.earliest.0 <= after && before <= now.latest.0);
    let status = system.status();
    println!("{status:?}");
    assert_eq!(status.carried, Some(0));
    system.refresh()?;
    Ok(())
}
