#[cfg(target_os = "linux")]
#[test]
#[ignore = "needs chrony synced"]
fn a_synced_kernel_gives_a_linux_clock() {
    use std::time::{SystemTime, UNIX_EPOCH};

    use bounded_clock::Clock;
    use bounded_clock::{LinuxClock, SystemClock};

    let wall = || {
        let since = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
        u64::try_from(since.as_nanos()).unwrap()
    };
    let clock = LinuxClock::detect().expect("chrony has synced the kernel");
    let (before, now, after) = (wall(), clock.now().unwrap(), wall());
    assert!(now.earliest.0 <= after && before <= now.latest.0);
    let status = clock.status();
    println!("kernel bound: ±{} µs", now.width() / 2_000);
    println!("{status:?}");
    let system = SystemClock::detect(bounded_clock::Servers::new(Vec::<String>::new())).unwrap();
    assert!(matches!(system, SystemClock::Linux(_)));
}
