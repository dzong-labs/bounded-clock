use std::{
    future::Future,
    net::{SocketAddr, UdpSocket},
    pin::Pin,
    sync::{
        Arc, Barrier,
        atomic::{AtomicBool, AtomicUsize, Ordering},
        mpsc,
    },
    task::{Context, Poll, Waker},
    time::Duration,
};

use bounded_clock::{Clock, ClockFault, Nanos, Reading};
use bounded_clock::{
    ClockError, DevClock, FaultCounts, Leap, ManualClock, ManualTime, NtpClock, Refresh, Servers,
    TimeSource,
};
use parking_lot::Mutex;
use tokio::time::timeout;

mod common;
use common::{
    DISPERSION, PRECISION, SECOND, START, TestResult, around, at, background, primed, time,
};

fn server(address: &str, ahead: Vec<u32>) -> TestResult<SocketAddr> {
    let socket = UdpSocket::bind(address)?;
    let address = socket.local_addr()?;
    background(move || {
        for seconds in ahead {
            let mut request = [0; 48];
            let (_, client) = socket.recv_from(&mut request)?;
            let sent = transmitted(&request);
            let now = sent.wrapping_add(u64::from(seconds) << 32).to_be_bytes();
            let mut reply = [0; 48];
            reply[0] = 0x24;
            reply[1] = 2;
            reply[3] = PRECISION;
            reply[8..12].copy_from_slice(&655u32.to_be_bytes());
            reply[24..32].copy_from_slice(&request[40..48]);
            reply[32..40].copy_from_slice(&now);
            reply[40..48].copy_from_slice(&now);
            socket.send_to(&reply, client)?;
        }
        Ok(())
    });
    Ok(address)
}

fn transmitted(request: &[u8; 48]) -> u64 {
    let [.., a, b, c, d, e, f, g, h] = *request;
    u64::from_be_bytes([a, b, c, d, e, f, g, h])
}

#[derive(Clone, Copy)]
enum Answer {
    Ahead(i32),
    Kiss(&'static [u8; 4]),
    Leap(u8),
    Off(i64),
}

fn counting(answers: Vec<Answer>) -> TestResult<(SocketAddr, Arc<AtomicUsize>)> {
    let socket = UdpSocket::bind("127.0.0.1:0")?;
    let address = socket.local_addr()?;
    let asked = Arc::new(AtomicUsize::new(0));
    let count = asked.clone();
    background(move || {
        let mut answers = answers.into_iter();
        loop {
            let mut request = [0; 48];
            let (_, client) = socket.recv_from(&mut request)?;
            count.fetch_add(1, Ordering::SeqCst);
            let Some(answer) = answers.next() else {
                continue;
            };
            socket.send_to(&reply(&request, answer), client)?;
        }
    });
    Ok((address, asked))
}

fn reply(request: &[u8; 48], answer: Answer) -> [u8; 48] {
    let sent = transmitted(request);
    let mut reply = [0; 48];
    reply[0] = 0x24;
    reply[1] = 2;
    reply[3] = PRECISION;
    reply[8..12].copy_from_slice(&655u32.to_be_bytes());
    reply[24..32].copy_from_slice(&request[40..48]);
    let mut now = sent;
    match answer {
        Answer::Ahead(seconds) => {
            now = sent.wrapping_add_signed(i64::from(seconds) << 32);
        }
        Answer::Kiss(code) => {
            reply[0] = 0xe4;
            reply[1] = 0;
            reply[12..16].copy_from_slice(code);
        }
        Answer::Leap(indicator) => reply[0] |= indicator << 6,
        Answer::Off(nanos) => {
            let fraction = (i128::from(nanos) << 32) / i128::from(SECOND);
            now = sent.wrapping_add_signed(fraction as i64);
        }
    }
    reply[32..40].copy_from_slice(&now.to_be_bytes());
    reply[40..48].copy_from_slice(&now.to_be_bytes());
    reply
}

fn gathered() -> TestResult<Vec<SocketAddr>> {
    let asked = Arc::new(Barrier::new(3));
    (0..3)
        .map(|_| answering_after(asked.clone(), || {}))
        .collect()
}

fn asked(count: &AtomicUsize) -> usize {
    count.load(Ordering::SeqCst)
}

fn trio(address: &str, ahead: Vec<u32>) -> TestResult<Vec<SocketAddr>> {
    (0..3).map(|_| server(address, ahead.clone())).collect()
}

fn counting_trio(answers: Vec<Answer>) -> TestResult<[SocketAddr; 3]> {
    Ok([
        counting(answers.clone())?.0,
        counting(answers.clone())?.0,
        counting(answers)?.0,
    ])
}

fn silent() -> TestResult<(UdpSocket, SocketAddr)> {
    let socket = UdpSocket::bind("127.0.0.1:0")?;
    let address = socket.local_addr()?;
    Ok((socket, address))
}

const PATIENCE: Duration = Duration::from_secs(4);

fn patient<S: ToString>(names: impl IntoIterator<Item = S>) -> Servers {
    Servers::new(names).answering_within(PATIENCE)
}

#[test]
fn a_dev_clock_counts_one_past_the_last_reading() {
    let clock = DevClock::default();
    assert_eq!(clock.now(), Ok(at(1, 1)));
    assert_eq!(clock.now(), Ok(at(2, 2)));
    let restarted = DevClock::starting_after(Nanos(41));
    assert_eq!(restarted.now(), Ok(at(42, 42)));
}

#[tokio::test]
async fn a_dev_clock_wait_moves_the_counter_past_the_time() -> TestResult {
    let clock = DevClock::default();
    clock.wait(Nanos(9)).await?;
    assert_eq!(clock.now(), Ok(at(10, 10)));
    clock.wait(Nanos(3)).await?;
    assert_eq!(clock.now(), Ok(at(11, 11)));
    Ok(())
}

fn poll<T>(wait: Pin<&mut impl Future<Output = T>>) -> Poll<T> {
    wait.poll(&mut Context::from_waker(Waker::noop()))
}

#[test]
fn a_manual_clock_holds_a_wait_until_earliest_passes() {
    let clock = ManualClock::new(at(5, 9));
    assert_eq!(clock.now(), Ok(at(5, 9)));
    let wait = clock.wait(Nanos(9));
    tokio::pin!(wait);
    assert!(poll(wait.as_mut()).is_pending());
    clock.set(at(9, 13));
    assert_eq!(clock.now(), Ok(at(9, 13)));
    assert!(poll(wait.as_mut()).is_pending());
    clock.set(at(10, 14));
    assert_eq!(poll(wait), Poll::Ready(Ok(())));
}

#[test]
fn a_manual_fault_ends_a_wait_and_every_reading() {
    let clock = ManualClock::new(at(5, 9));
    let wait = clock.wait(Nanos(9));
    tokio::pin!(wait);
    assert!(poll(wait.as_mut()).is_pending());
    clock.fault(ClockFault::Drifted);
    assert_eq!(poll(wait), Poll::Ready(Err(ClockFault::Drifted)));
    assert_eq!(clock.now(), Err(ClockFault::Drifted));
    clock.set(at(5, 9));
    assert_eq!(clock.now(), Ok(at(5, 9)));
}

#[test]
fn an_ntp_clock_reads_the_servers_time() -> TestResult {
    let clock = primed(patient(trio("127.0.0.1:0", vec![3])?))?;
    assert_eq!(clock.now()?, around(START + 3 * SECOND));
    Ok(())
}

#[test]
fn an_ntp_clock_reaches_a_server_over_ipv6() -> TestResult {
    if UdpSocket::bind("[::1]:0").is_ok() {
        let clock = primed(patient(trio("[::1]:0", vec![0])?))?;
        assert_eq!(clock.now()?, around(START));
    }
    Ok(())
}

#[test]
fn servers_that_disagree_fail_the_sync() -> TestResult {
    let servers = [
        server("127.0.0.1:0", vec![0])?,
        server("127.0.0.1:0", vec![100])?,
        server("127.0.0.1:0", vec![200])?,
    ];
    assert!(matches!(
        primed(patient(servers)),
        Err(ClockError::Disagree)
    ));
    Ok(())
}

#[test]
fn a_server_that_doesnt_answer_is_skipped() -> TestResult {
    let (_socket, quiet) = silent()?;
    let clock = primed(patient(
        [vec![quiet], trio("127.0.0.1:0", vec![2])?].concat(),
    ))?;
    assert_eq!(clock.now()?, around(START + 2 * SECOND));
    Ok(())
}

#[test]
fn a_sync_with_no_answer_fails() -> TestResult {
    let (_socket, quiet) = silent()?;
    assert!(matches!(
        primed(Servers::new([quiet])),
        Err(ClockError::Io(_))
    ));
    let none: [&str; 0] = [];
    assert!(matches!(
        primed(Servers::new(none)),
        Err(ClockError::NoServers)
    ));
    Ok(())
}

#[test]
fn a_resync_adds_to_the_window_and_a_failed_one_keeps_it() -> TestResult {
    let clock = primed(patient(trio("127.0.0.1:0", vec![3, 3])?))?;
    assert_eq!(clock.now()?, around(START + 3 * SECOND));
    clock.resync()?;
    assert_eq!(clock.now()?, around(START + 3 * SECOND));
    assert!(matches!(clock.resync(), Err(ClockError::Io(_))));
    assert_eq!(clock.now()?, around(START + 3 * SECOND));
    Ok(())
}

#[test]
fn a_resync_that_disagrees_is_a_drift_until_one_that_agrees() -> TestResult {
    let (time, clock) = driven_by(vec![0, 50, 50])?;
    assert_eq!(clock.now()?, around(START));
    time.advance(Duration::from_secs(1));
    assert!(matches!(
        clock.resync(),
        Err(ClockError::Fault(ClockFault::Drifted))
    ));
    assert_eq!(clock.now(), Err(ClockFault::Drifted));
    time.advance(Duration::from_secs(1));
    assert!(matches!(
        clock.resync(),
        Err(ClockError::Fault(ClockFault::Drifted))
    ));
    assert_eq!(clock.now()?, around(START + 52 * SECOND));
    Ok(())
}

#[tokio::test(start_paused = true)]
async fn an_ntp_clock_waits_until_earliest_passes() -> TestResult {
    let (time, clock) = driven(1)?;
    let stamped = clock.now()?;
    let wait = clock.wait(stamped.latest);
    tokio::pin!(wait);
    assert!(timeout(Duration::ZERO, &mut wait).await.is_err());
    time.advance(Duration::from_nanos(stamped.width()) + Duration::from_millis(1));
    timeout(Duration::from_secs(5), wait).await??;
    assert!(clock.now()?.earliest > stamped.latest);
    Ok(())
}

#[test]
fn an_ntp_clock_reads_its_time_source() -> TestResult {
    let time = time();
    let clock = NtpClock::prime_with(patient(trio("127.0.0.1:0", vec![3])?), time.clone())?;
    let reading = |clock: &NtpClock<Arc<ManualTime>>| -> TestResult<u64> {
        let now = clock.now()?;
        Ok((now.earliest.0 + now.latest.0) / 2)
    };
    assert!(reading(&clock)?.abs_diff(START + 3 * SECOND) <= 1);
    let now = clock.now()?;
    assert_eq!(now.width(), 2 * DISPERSION + 2);
    time.advance(Duration::from_secs(1));
    assert!(reading(&clock)?.abs_diff(START + 4 * SECOND) <= 1);
    Ok(())
}

#[test]
fn a_small_step_either_way_widens_the_reading_by_its_size() -> TestResult {
    for by in [5_000_000, -5_000_000] {
        let (time, clock) = driven(1)?;
        let before = clock.now()?;
        time.step(by);
        let after = clock.now()?;
        assert_eq!(after.earliest, before.earliest);
        assert_eq!(after.latest.0, before.latest.0 + 5_000_000);
    }
    Ok(())
}

fn resynced_half_a_second_behind()
-> TestResult<(Arc<ManualTime>, NtpClock<Arc<ManualTime>>, Reading)> {
    let time = time();
    let answers = vec![Answer::Ahead(0), Answer::Off(-500_000_000)];
    let clock = NtpClock::prime_with(patient(counting_trio(answers)?), time.clone())?;
    let before = clock.now()?;
    assert!(clock.resync().is_err());
    Ok((time, clock, before))
}

#[test]
fn a_status_reports_a_regressed_clock_without_counting_or_latching_it() -> TestResult {
    let (time, clock, before) = resynced_half_a_second_behind()?;
    let status = clock.status();
    assert!(
        matches!(status.fault, Some(ClockFault::Regressed { .. })),
        "{status:?}"
    );
    assert_eq!(status.faults.regressed, 0);
    time.advance(Duration::from_millis(500));
    assert_eq!(clock.status().fault, None);
    let caught_up = clock.now()?;
    assert_eq!(caught_up.earliest, before.earliest);
    assert_eq!(clock.status().faults.regressed, 0);
    Ok(())
}

#[tokio::test(start_paused = true)]
async fn a_wait_on_a_regressed_clock_ends_with_the_fault() -> TestResult {
    let (_, clock, before) = resynced_half_a_second_behind()?;
    let waited = timeout(Duration::from_secs(1), clock.wait(before.latest)).await?;
    assert!(
        matches!(waited, Err(ClockFault::Regressed { .. })),
        "{waited:?}"
    );
    assert_eq!(clock.status().faults.regressed, 1);
    Ok(())
}

fn driven(answers: usize) -> TestResult<(Arc<ManualTime>, NtpClock<Arc<ManualTime>>)> {
    driven_by(vec![0; answers])
}

fn driven_by(ahead: Vec<u32>) -> TestResult<(Arc<ManualTime>, NtpClock<Arc<ManualTime>>)> {
    let time = time();
    let servers = trio("127.0.0.1:0", ahead)?;
    let clock = NtpClock::prime_with(patient(servers), time.clone())?;
    Ok((time, clock))
}

#[test]
fn a_step_either_way_faults_the_clock_until_a_resync() -> TestResult {
    for by in [20_000_000, -20_000_000] {
        let (time, clock) = driven(2)?;
        time.step(by);
        assert_eq!(clock.now(), Err(ClockFault::Jumped { by }));
        clock.resync()?;
        assert!(clock.now().is_ok());
    }
    Ok(())
}

#[test]
fn a_suspend_the_monotonic_clock_misses_is_a_jump() -> TestResult {
    let (time, clock) = driven(2)?;
    time.step(60_000_000_000);
    assert_eq!(clock.now(), Err(ClockFault::Jumped { by: 60_000_000_000 }));
    clock.resync()?;
    assert!(clock.now().is_ok());
    Ok(())
}

#[test]
fn a_minute_on_every_clock_widens_the_bound() -> TestResult {
    let (time, clock) = driven(1)?;
    let before = clock.now()?;
    time.advance(Duration::from_secs(60));
    let after = clock.now()?;
    assert_eq!(after.width() - before.width(), 60_030_120);
    assert!(after.earliest.0 <= time.wall() && time.wall() <= after.latest.0);
    Ok(())
}

#[test]
fn a_failed_resync_leaves_the_bound_growing_from_each_sample() -> TestResult {
    let (time, clock) = driven(1)?;
    let before = clock.now()?.width();
    time.advance(Duration::from_secs(10));
    assert!(matches!(clock.resync(), Err(ClockError::Io(_))));
    assert_eq!(clock.now()?.width() - before, 10_005_020);
    Ok(())
}

#[tokio::test(start_paused = true)]
async fn a_long_outage_refuses_waits_instead_of_hanging_them() -> TestResult {
    let (time, clock) = driven(1)?;
    let stamped = clock.now()?;
    time.advance(Duration::from_secs(35 * 60));
    assert_eq!(clock.now(), Err(ClockFault::Unsynchronized));
    let wait = timeout(Duration::from_secs(1), clock.wait(stamped.latest)).await;
    assert_eq!(wait?, Err(ClockFault::Unsynchronized));
    assert!(matches!(clock.resync(), Err(ClockError::Io(_))));
    assert_eq!(clock.now(), Err(ClockFault::Unsynchronized));
    Ok(())
}

#[tokio::test(start_paused = true)]
async fn a_wait_across_a_suspend_faults_only_if_it_reads_before_a_sync() -> TestResult {
    for synced in [false, true] {
        let (time, clock) = driven(2)?;
        let wait = clock.wait(clock.now()?.latest);
        tokio::pin!(wait);
        assert!(timeout(Duration::ZERO, &mut wait).await.is_err());
        time.suspend(Duration::from_secs(60));
        if synced {
            clock.resync()?;
        }
        let expected = if synced {
            Ok(())
        } else {
            Err(ClockFault::Unsynchronized)
        };
        assert_eq!(timeout(Duration::from_secs(1), wait).await?, expected);
    }
    Ok(())
}

#[test]
fn a_falseticker_is_outvoted_and_named() -> TestResult {
    let honest = counting_trio(vec![Answer::Ahead(0)])?;
    let (wrong, _) = counting(vec![Answer::Ahead(100)])?;
    let servers: Vec<_> = honest.into_iter().chain([wrong]).collect();
    let clock = primed(patient(servers))?;
    assert_eq!(clock.now()?, around(START));
    assert_eq!(clock.last_sync().falsetickers, vec![wrong.to_string()]);
    Ok(())
}

#[test]
fn two_wrong_servers_of_four_fail_the_sync() -> TestResult {
    let servers = [0, 0, 100, -100]
        .into_iter()
        .map(|ahead| Ok(counting(vec![Answer::Ahead(ahead)])?.0))
        .collect::<TestResult<Vec<_>>>()?;
    assert!(matches!(
        primed(patient(servers)),
        Err(ClockError::Disagree)
    ));
    Ok(())
}

#[test]
fn a_sync_asks_every_server_at_once() -> TestResult {
    let clock = primed(patient(gathered()?))?;
    assert!(clock.last_sync().unanswered.is_empty());
    assert_eq!(clock.now()?, around(START));
    Ok(())
}

#[test]
fn a_rate_kiss_holds_the_server_off_for_twice_the_poll() -> TestResult {
    let time = time();
    let (kisser, kissed) = counting(vec![
        Answer::Kiss(b"RATE"),
        Answer::Ahead(0),
        Answer::Ahead(0),
        Answer::Ahead(0),
    ])?;
    let honest = counting_trio(vec![Answer::Ahead(0); 7])?;
    let servers: Vec<_> = [kisser].into_iter().chain(honest).collect();
    let clock = NtpClock::prime_with(patient(servers), time.clone())?;
    assert_eq!(
        clock.last_sync().kissed,
        vec![(kisser.to_string(), *b"RATE")]
    );
    clock.resync()?;
    assert_eq!(asked(&kissed), 1);
    time.advance(Duration::from_secs(127));
    clock.resync()?;
    assert_eq!(asked(&kissed), 1);
    time.advance(Duration::from_secs(1));
    clock.resync()?;
    assert_eq!(asked(&kissed), 2);
    assert!(clock.last_sync().kissed.is_empty());
    time.advance(Duration::from_secs(127));
    clock.resync()?;
    assert_eq!(asked(&kissed), 2);
    time.advance(Duration::from_secs(1));
    clock.resync()?;
    assert_eq!(asked(&kissed), 3);
    clock.resync()?;
    assert_eq!(asked(&kissed), 4);
    Ok(())
}

#[test]
fn a_deny_kiss_holds_the_server_for_1024_seconds() -> TestResult {
    let time = time();
    let (denier, denied) = counting(vec![Answer::Kiss(b"DENY"), Answer::Ahead(0)])?;
    let honest = counting_trio(vec![Answer::Ahead(0); 3])?;
    let servers = [vec![denier], honest.to_vec()].concat();
    let clock = NtpClock::prime_with(patient(servers), time.clone())?;
    assert_eq!(clock.last_sync().denied, vec![denier.to_string()]);
    time.advance(Duration::from_secs(1_023));
    clock.resync()?;
    assert_eq!(asked(&denied), 1);
    assert_eq!(clock.last_sync().denied, vec![denier.to_string()]);
    assert!(clock.last_sync().kissed.is_empty());
    assert!(clock.last_sync().overridden.is_empty());
    time.advance(Duration::from_secs(1));
    clock.resync()?;
    assert_eq!(asked(&denied), 2);
    assert!(clock.last_sync().denied.is_empty());
    let (alone, _) = counting(vec![Answer::Kiss(b"DENY")])?;
    assert!(matches!(
        primed(patient([alone])),
        Err(ClockError::Kiss(code)) if &code == b"DENY"
    ));
    Ok(())
}

#[test]
fn kisses_that_would_break_quorum_are_overridden() -> TestResult {
    let time = time();
    let servers = counting_trio(vec![
        Answer::Ahead(0),
        Answer::Kiss(b"DENY"),
        Answer::Ahead(0),
    ])?;
    let clock = NtpClock::prime_with(patient(servers), time.clone())?;
    assert!(matches!(clock.resync(), Err(ClockError::Kiss(code)) if &code == b"DENY"));
    clock.resync()?;
    let names: Vec<_> = servers.iter().map(SocketAddr::to_string).collect();
    assert_eq!(clock.last_sync().overridden, names);
    assert!(clock.last_sync().denied.is_empty());
    Ok(())
}

#[test]
fn only_as_many_kisses_as_quorum_needs_are_overridden_soonest_first() -> TestResult {
    let time = time();
    let (first, _) = counting(vec![Answer::Kiss(b"RATE"), Answer::Ahead(0)])?;
    let (second, asked_second) = counting(vec![Answer::Ahead(0), Answer::Kiss(b"RATE")])?;
    let honest = [
        counting(vec![Answer::Ahead(0); 3])?.0,
        counting(vec![Answer::Ahead(0); 3])?.0,
    ];
    let servers: Vec<_> = [first, second].into_iter().chain(honest).collect();
    let clock = NtpClock::prime_with(patient(servers), time.clone())?;
    time.advance(Duration::from_secs(1));
    assert!(matches!(
        clock.resync(),
        Err(ClockError::TooFewAnswers { answered: 2 })
    ));
    clock.resync()?;
    assert_eq!(clock.last_sync().overridden, vec![first.to_string()]);
    assert_eq!(asked(&asked_second), 2);
    Ok(())
}

#[test]
fn a_kiss_that_leaves_quorum_is_honored() -> TestResult {
    let time = time();
    let (kisser, kissed) = counting(vec![Answer::Kiss(b"RATE")])?;
    let honest = counting_trio(vec![Answer::Ahead(0); 2])?;
    let servers = [vec![kisser], honest.to_vec()].concat();
    let clock = NtpClock::prime_with(patient(servers), time.clone())?;
    clock.resync()?;
    assert_eq!(asked(&kissed), 1);
    assert!(clock.last_sync().overridden.is_empty());
    Ok(())
}

#[test]
fn a_name_is_resolved_again_on_every_sync() -> TestResult {
    let (first, asked_first) = counting(vec![Answer::Ahead(0)])?;
    let (second, asked_second) = counting(vec![Answer::Ahead(0)])?;
    let others = counting_trio(vec![Answer::Ahead(0); 2])?;
    let address = Arc::new(Mutex::new(first));
    let resolving = address.clone();
    let servers = patient(["moving.test:123", "b.test:123", "c.test:123"]).resolving_with(
        move |name: &str| {
            Ok(vec![match name {
                "moving.test:123" => *resolving.lock(),
                "b.test:123" => others[0],
                _ => others[1],
            }])
        },
    );
    let clock = primed(servers)?;
    *address.lock() = second;
    clock.resync()?;
    assert_eq!((asked(&asked_first), asked(&asked_second)), (1, 1));
    Ok(())
}

#[test]
fn a_failed_resync_reports_what_it_found() -> TestResult {
    let servers = counting_trio(vec![Answer::Ahead(0)])?;
    let clock = primed(patient(servers))?;
    assert!(clock.last_sync().unanswered.is_empty());
    assert!(matches!(clock.resync(), Err(ClockError::Io(_))));
    let names: Vec<_> = servers.iter().map(SocketAddr::to_string).collect();
    assert_eq!(clock.last_sync().unanswered, names);
    Ok(())
}

#[test]
fn a_leap_second_a_server_announces_is_noted() -> TestResult {
    for (indicator, leaps) in [
        (0, vec![]),
        (1, vec![Leap::Insert]),
        (2, vec![Leap::Delete]),
    ] {
        let servers = counting_trio(vec![Answer::Leap(indicator)])?;
        let clock = primed(patient(servers))?;
        assert_eq!(clock.last_sync().leaps, leaps);
    }
    Ok(())
}

#[test]
fn a_leap_one_agreeing_server_announces_is_heeded_over_a_silent_majority() -> TestResult {
    let servers = [
        counting(vec![Answer::Leap(1)])?.0,
        counting(vec![Answer::Ahead(0)])?.0,
        counting(vec![Answer::Ahead(0)])?.0,
    ];
    let clock = primed(patient(servers))?;
    assert_eq!(clock.last_sync().leaps, [Leap::Insert]);
    let servers = [
        counting(vec![Answer::Leap(2)])?.0,
        counting(vec![Answer::Leap(1)])?.0,
        counting(vec![Answer::Leap(2)])?.0,
    ];
    let clock = primed(patient(servers))?;
    assert_eq!(clock.last_sync().leaps, [Leap::Insert, Leap::Delete]);
    Ok(())
}

#[test]
fn a_refresh_takes_a_sample_from_the_servers() -> TestResult {
    let (time, ntp) = driven_by(vec![0, 50])?;
    time.advance(Duration::from_secs(1));
    assert!(matches!(
        Refresh::refresh(&ntp),
        Err(ClockError::Fault(ClockFault::Drifted))
    ));
    Ok(())
}

#[test]
fn two_of_three_agreeing_servers_pass_the_sync() -> TestResult {
    let honest = counting_trio(vec![Answer::Ahead(0)])?;
    let (wrong, _) = counting(vec![Answer::Ahead(100)])?;
    let clock = primed(patient([honest[0], honest[1], wrong]))?;
    assert_eq!(clock.now()?, around(START));
    assert_eq!(clock.last_sync().falsetickers, vec![wrong.to_string()]);
    Ok(())
}

#[test]
fn fewer_than_three_answers_fail_the_sync_and_are_reported() -> TestResult {
    let (_quiet, unreachable) = silent()?;
    let two = [
        counting(vec![Answer::Ahead(0)])?.0,
        unreachable,
        counting(vec![Answer::Ahead(0)])?.0,
    ];
    assert!(matches!(
        primed(patient(two)),
        Err(ClockError::TooFewAnswers { answered: 2 })
    ));
    let staying = counting_trio(vec![Answer::Ahead(0); 2])?;
    let (leaving, _) = counting(vec![Answer::Ahead(0)])?;
    let servers = [staying[0], staying[1], leaving, unreachable];
    let clock = primed(patient(servers))?;
    let before = clock.now()?;
    assert!(matches!(
        clock.resync(),
        Err(ClockError::TooFewAnswers { answered: 2 })
    ));
    assert_eq!(
        clock.last_sync().unanswered,
        vec![leaving.to_string(), unreachable.to_string()]
    );
    let after = clock.now()?;
    assert_eq!(after, before);
    assert_eq!(
        ClockError::TooFewAnswers { answered: 2 }.to_string(),
        "2 of the NTP servers answered; a sync needs 3"
    );
    Ok(())
}

#[test]
fn a_status_reports_the_clock_without_counting_or_disturbing_it() -> TestResult {
    let (time, clock) = driven(3)?;
    let status = clock.status();
    assert_eq!(status.width, Some(19_990_924));
    assert_eq!(status.fault, None);
    assert_eq!(status.faults, FaultCounts::default());
    assert_eq!(status.since_sample, Some(Duration::ZERO));
    assert_eq!(status.failed_syncs, 0);
    assert_eq!(status.drift.map(|drift| drift.allowance), Some(500_251));
    assert!(
        status
            .last_sync
            .is_some_and(|report| report.unanswered.is_empty())
    );
    time.advance(Duration::from_secs(7));
    assert_eq!(clock.status().since_sample, Some(Duration::from_secs(7)));
    time.step(20_000_000);
    let status = clock.status();
    assert_eq!(status.fault, Some(ClockFault::Jumped { by: 20_000_000 }));
    assert_eq!(status.faults.jumped, 0);
    assert!(clock.now().is_err());
    assert_eq!(clock.status().faults.jumped, 1);
    clock.resync()?;
    clock.resync()?;
    assert!(matches!(clock.resync(), Err(ClockError::Io(_))));
    assert_eq!(clock.status().failed_syncs, 1);
    Ok(())
}

#[test]
fn a_drift_found_by_a_resync_is_counted() -> TestResult {
    let (time, clock) = driven_by(vec![0, 50])?;
    time.advance(Duration::from_secs(1));
    assert!(clock.resync().is_err());
    let status = clock.status();
    assert_eq!((status.faults.drifted, status.failed_syncs), (1, 0));
    Ok(())
}

fn pick(good: &[SocketAddr; 3], name: &str) -> SocketAddr {
    match name {
        "a.test:123" => good[0],
        "b.test:123" => good[1],
        _ => good[2],
    }
}

fn closed() -> TestResult<SocketAddr> {
    Ok(UdpSocket::bind("127.0.0.1:0")?.local_addr()?)
}

#[test]
fn an_address_that_refuses_gives_way_to_the_next() -> TestResult {
    let good = counting_trio(vec![Answer::Ahead(0)])?;
    let refusing = closed()?;
    let names = ["a.test:123", "b.test:123", "c.test:123"];
    let servers =
        patient(names).resolving_with(move |name: &str| Ok(vec![refusing, pick(&good, name)]));
    let clock = primed(servers)?;
    assert!(clock.last_sync().unanswered.is_empty());
    Ok(())
}

#[test]
fn a_slow_resolver_leaves_its_server_unanswered_in_time() -> TestResult {
    let good = counting_trio(vec![Answer::Ahead(0)])?;
    let names = ["a.test:123", "b.test:123", "c.test:123", "slow.test:123"];
    let (release, released) = mpsc::channel::<()>();
    let released = Mutex::new(released);
    let finished = Arc::new(AtomicBool::new(false));
    let done = finished.clone();
    let servers = patient(names).resolving_with(move |name: &str| {
        if name == "slow.test:123" {
            let _ = released.lock().recv_timeout(PATIENCE * 3);
            done.store(true, Ordering::SeqCst);
        }
        Ok(vec![pick(&good, name)])
    });
    let clock = primed(servers)?;
    assert!(!finished.load(Ordering::SeqCst));
    assert_eq!(
        clock.last_sync().unanswered,
        vec!["slow.test:123".to_owned()]
    );
    drop(release);
    Ok(())
}

#[test]
fn a_silent_address_gives_the_next_its_share_of_the_time() -> TestResult {
    let good = counting_trio(vec![Answer::Ahead(0)])?;
    let (_quiet, silent_address) = silent()?;
    let names = ["a.test:123", "b.test:123", "c.test:123"];
    let servers = patient(names)
        .resolving_with(move |name: &str| Ok(vec![silent_address, pick(&good, name)]));
    let clock = primed(servers)?;
    assert!(clock.last_sync().unanswered.is_empty());
    Ok(())
}

#[test]
fn a_dev_clock_stops_at_the_end_of_time() {
    let clock = DevClock::starting_after(Nanos(u64::MAX - 1));
    assert_eq!(clock.now(), Ok(at(u64::MAX, u64::MAX)));
    assert_eq!(clock.now(), Ok(at(u64::MAX, u64::MAX)));
}

#[tokio::test]
async fn a_dev_clock_wait_until_the_end_of_time_stops_it_there() -> TestResult {
    let clock = DevClock::default();
    clock.wait(Nanos(u64::MAX)).await?;
    assert_eq!(clock.now(), Ok(at(u64::MAX, u64::MAX)));
    Ok(())
}

fn straying() -> TestResult<SocketAddr> {
    let socket = UdpSocket::bind("127.0.0.1:0")?;
    let address = socket.local_addr()?;
    background(move || {
        loop {
            let mut request = [0; 48];
            let (_, client) = socket.recv_from(&mut request)?;
            let mut client_packet = reply(&request, Answer::Ahead(0));
            client_packet[0] = 0x23;
            socket.send_to(&client_packet, client)?;
            let mut other = request;
            other[47] ^= 1;
            socket.send_to(&reply(&other, Answer::Ahead(0)), client)?;
            socket.send_to(&reply(&request, Answer::Ahead(0)), client)?;
        }
    });
    Ok(address)
}

#[test]
fn stray_datagrams_before_a_reply_are_skipped() -> TestResult {
    let servers = (0..3).map(|_| straying()).collect::<TestResult<Vec<_>>>()?;
    let clock = primed(patient(servers))?;
    assert!(clock.last_sync().unanswered.is_empty());
    assert_eq!(clock.now()?, around(START));
    Ok(())
}

fn answering_after(
    asked: Arc<Barrier>,
    step: impl FnOnce() + Send + 'static,
) -> TestResult<SocketAddr> {
    let socket = UdpSocket::bind("127.0.0.1:0")?;
    let address = socket.local_addr()?;
    background(move || {
        let mut request = [0; 48];
        let (_, client) = socket.recv_from(&mut request)?;
        asked.wait();
        step();
        socket.send_to(&reply(&request, Answer::Ahead(0)), client)?;
        Ok(())
    });
    Ok(address)
}

fn acting_in_the_second_sync<const N: usize>(
    answers: [Answer; N],
    act: impl Fn() + Send + Sync + 'static,
) -> TestResult<Vec<SocketAddr>> {
    let asked = Arc::new(Barrier::new(3));
    let act = Arc::new(act);
    (0..3)
        .map(|server| {
            let socket = UdpSocket::bind("127.0.0.1:0")?;
            let address = socket.local_addr()?;
            let (asked, act) = (asked.clone(), act.clone());
            background(move || {
                for (sync, answer) in answers.into_iter().enumerate() {
                    let mut request = [0; 48];
                    let (_, client) = socket.recv_from(&mut request)?;
                    asked.wait();
                    if sync == 1 && server == 0 {
                        act();
                    }
                    asked.wait();
                    socket.send_to(&reply(&request, answer), client)?;
                }
                Ok(())
            });
            Ok(address)
        })
        .collect()
}

fn stepping(time: &Arc<ManualTime>, by: i64, answers: [Answer; 3]) -> TestResult<Vec<SocketAddr>> {
    let time = time.clone();
    acting_in_the_second_sync(answers, move || time.step(by))
}

fn assert_holds(reading: Reading, actual: u64) {
    assert!(
        reading.earliest.0 <= actual && actual <= reading.latest.0,
        "{actual}: {reading:?}"
    );
}

// One sample, its middle within the nanosecond an NTP fraction rounds away.
fn assert_read(clock: &NtpClock<Arc<ManualTime>>, actual: u64) -> TestResult {
    let now = clock.now()?;
    assert_holds(now, actual);
    assert_eq!(now.width(), around(actual).width(), "{now:?}");
    Ok(())
}

// A pause, which the system clock counts and the other clocks don't, moves
// actual time with the system clock. The servers stamp the request's time, or
// that and the pause, so it falls after their stamps or before.
fn paused(pause: i64, before_the_stamps: bool) -> [Answer; 3] {
    let stamped = if before_the_stamps {
        Answer::Off(pause)
    } else {
        Answer::Ahead(0)
    };
    [Answer::Ahead(0), stamped, Answer::Ahead(0)]
}

#[test]
fn a_pause_during_a_sync_widens_the_sample() -> TestResult {
    // A pause after the stamps widens both samples; one before them is in the
    // stamps, which leaves the older sample's end where it was.
    for (before_the_stamps, widenings) in [(false, 2), (true, 1)] {
        for pause in [5_000_000, 10_000_000] {
            let time = time();
            let servers = stepping(&time, pause, paused(pause, before_the_stamps))?;
            let clock = NtpClock::prime_with(patient(servers), time.clone())?;
            clock.resync()?;
            let now = clock.now()?;
            assert_holds(now, START + pause.cast_unsigned());
            let width = around(START).width() + widenings * pause.unsigned_abs();
            // An offset stamp rounds, by up to a nanosecond.
            assert!(now.width().abs_diff(width) <= 1, "{pause}: {now:?}");
        }
    }
    Ok(())
}

fn a_sync_past_the_jump_limit_fails(by: i64, answers: [Answer; 3], actual: u64) -> TestResult {
    let time = time();
    let servers = stepping(&time, by, answers)?;
    let clock = NtpClock::prime_with(patient(servers), time.clone())?;
    let synced = clock.resync();
    assert!(
        matches!(synced, Err(ClockError::Fault(ClockFault::Jumped { by: jumped })) if jumped == by),
        "{by}: {synced:?}"
    );
    let status = clock.status();
    assert_eq!((status.failed_syncs, status.faults.jumped), (1, 1), "{by}");
    assert_eq!(clock.now(), Err(ClockFault::Jumped { by }));
    clock.resync()?;
    assert_read(&clock, actual)
}

#[test]
fn a_pause_during_a_sync_past_the_jump_limit_fails_it() -> TestResult {
    const PAUSE: i64 = 50_000_000;
    for before_the_stamps in [false, true] {
        let answers = paused(PAUSE, before_the_stamps);
        a_sync_past_the_jump_limit_fails(PAUSE, answers, START + PAUSE.cast_unsigned())?;
    }
    Ok(())
}

fn widened(reading: Reading, by: u64) -> Reading {
    at(reading.earliest.0 - by, reading.latest.0 + by)
}

#[test]
fn a_step_during_a_sync_moves_actual_time_with_the_unslewed_clock() -> TestResult {
    for by in [5_000_000i64, -5_000_000] {
        let time = time();
        let asked = Arc::new(Barrier::new(3));
        let stepped = time.clone();
        let servers = vec![
            answering_after(asked.clone(), || {})?,
            answering_after(asked.clone(), || {})?,
            answering_after(asked, move || stepped.step(by))?,
        ];
        let clock = NtpClock::prime_with(patient(servers), time.clone())?;
        assert_eq!(time.wall(), START.wrapping_add_signed(by));
        assert_eq!(
            clock.now()?,
            widened(around(START), by.unsigned_abs()),
            "{by}"
        );
    }
    Ok(())
}

#[test]
fn a_step_during_a_sync_past_the_jump_limit_fails_it() -> TestResult {
    for by in [50_000_000i64, -50_000_000] {
        // Once stepped, the system clock is `by` from the servers' time.
        let answers = [Answer::Ahead(0), Answer::Ahead(0), Answer::Off(-by)];
        a_sync_past_the_jump_limit_fails(by, answers, START)?;
    }
    Ok(())
}

const MONTH_END: u64 = 1_798_761_600 * SECOND;

#[test]
fn a_clock_wont_read_past_an_announced_leap_second_until_it_resyncs() -> TestResult {
    for (indicator, until_certainly_past) in [(1, 2), (2, 1)] {
        let time = Arc::new(ManualTime::new(MONTH_END - 3 * SECOND));
        let servers = counting_trio(vec![
            Answer::Leap(indicator),
            Answer::Ahead(0),
            Answer::Ahead(0),
        ])?;
        let clock = NtpClock::prime_with(patient(servers), time.clone())?;
        time.advance(Duration::from_secs(1));
        assert!(clock.now().is_ok());
        time.advance(Duration::from_secs(1));
        assert_eq!(clock.now(), Err(ClockFault::Unsynchronized));
        assert_eq!(clock.status().fault, Some(ClockFault::Unsynchronized));
        clock.resync()?;
        assert_eq!(clock.now(), Err(ClockFault::Unsynchronized));
        time.advance(Duration::from_secs(until_certainly_past));
        clock.resync()?;
        assert!(clock.now().is_ok());
    }
    Ok(())
}

// chrony corrects an offset by slewing `CLOCK_BOOTTIME` along with the system
// clock, far past the drift limit, so samples must age on a clock it leaves
// alone.
struct Slewed {
    time: Arc<ManualTime>,
    clock: NtpClock<Arc<ManualTime>>,
}

impl Slewed {
    /// Synced while the system clock is `error` ns ahead of actual time, with
    /// servers that find it `later` ns ahead at each resync.
    fn synced(error: i64, later: &[i64]) -> TestResult<Self> {
        let time = Arc::new(ManualTime::new(START.saturating_add_signed(error)));
        let errors = std::iter::once(error).chain(later.iter().copied());
        let answers = errors.map(|error| Answer::Off(-error)).collect();
        let clock = NtpClock::prime_with(patient(counting_trio(answers)?), time.clone())?;
        Ok(Self { time, clock })
    }

    fn pass(&self, actual: u64, ppm: i64) -> TestResult {
        let counted = actual.saturating_add_signed(i64::try_from(actual)? * ppm / 1_000_000);
        self.time
            .advance_slewed(Duration::from_nanos(actual), Duration::from_nanos(counted));
        Ok(())
    }

    fn holds(&self) -> TestResult {
        let reading = self.clock.now()?;
        let actual = START + self.time.unslewed();
        assert!(
            reading.earliest.0 <= actual && actual <= reading.latest.0,
            "{actual} not in {reading:?}"
        );
        Ok(())
    }
}

#[test]
fn a_reading_holds_actual_time_while_the_system_clock_is_slewed() -> TestResult {
    // The system clock's error at the sync, and the slew that corrects it.
    for (error, ppm, duration) in [
        (30_000_000, -9_375, 3_200_000_000),
        (100_000_000, -83_333, 1_200_000_000),
        (-100_000_000, 83_333, 1_200_000_000),
        (900_000_000, -83_333, 10_800_000_000),
    ] {
        let slewed = Slewed::synced(error, &[])?;
        slewed.pass(duration, ppm)?;
        slewed.holds()?;
    }
    Ok(())
}

// Aged on the slewed clock, the first sample still overlapped the next one
// after a 50 ms slew, and the two met 8 ms short of actual time.
#[test]
fn a_resync_after_a_slew_holds_actual_time() -> TestResult {
    for millis in [30_u64, 40, 50, 100] {
        let error = millis * 1_000_000;
        let slewed = Slewed::synced(error.cast_signed(), &[0])?;
        slewed.pass(error * 12, -83_333)?;
        slewed.pass(64 * SECOND - error * 12, 0)?;
        slewed.holds()?;
        slewed.clock.resync()?;
        slewed.holds()?;
    }
    Ok(())
}

#[test]
fn a_slew_leaves_the_sample_age_and_the_measured_drift_alone() -> TestResult {
    let slewed = Slewed::synced(100_000_000, &[100_000_000, 0])?;
    slewed.pass(64 * SECOND, 0)?;
    slewed.clock.resync()?;
    slewed.pass(64 * SECOND, -1_562)?;
    let age = slewed.clock.status().since_sample;
    assert_eq!(age, Some(Duration::from_secs(64)));
    slewed.clock.resync()?;
    let measured = slewed.clock.status().drift.and_then(|drift| drift.measured);
    assert!(
        measured.is_some_and(|(low, high)| low <= 0 && 0 <= high),
        "{measured:?}"
    );
    Ok(())
}

#[test]
fn a_clock_measured_past_the_drift_limit_counts_each_faulting_read() -> TestResult {
    let slewed = Slewed::synced(0, &[0])?;
    let actual = Duration::from_secs(128);
    slewed
        .time
        .advance_slewed(actual + actual * 8 / 10_000, actual);
    let drifted = ClockError::Fault(ClockFault::Drifted);
    let resynced = slewed.clock.resync().map_err(|error| error.to_string());
    assert_eq!(resynced, Err(drifted.to_string()));
    assert_eq!(slewed.clock.now(), Err(ClockFault::Drifted));
    assert_eq!(slewed.clock.now(), Err(ClockFault::Drifted));
    let status = slewed.clock.status();
    assert_eq!(status.fault, Some(ClockFault::Drifted));
    assert_eq!(status.faults.drifted, 3);
    let measured = status.drift.and_then(|drift| drift.measured);
    assert!(
        measured.is_some_and(|(_, high)| high < -500_000),
        "{measured:?}"
    );
    Ok(())
}

#[derive(Clone, Copy, Default, Debug)]
struct Back {
    monotonic: u64,
    unslewed: u64,
    awake: u64,
}

// A source that breaks its promise: its clocks fall behind a `ManualTime` by
// what a test sets, at once or once it has been read some more times.
struct Backing {
    time: ManualTime,
    now: Mutex<Back>,
    due: Mutex<Vec<(usize, Back)>>,
    reads: AtomicUsize,
}

impl Backing {
    fn new() -> Arc<Self> {
        let up = Duration::from_secs(10);
        let time = ManualTime::new(START - 10 * SECOND);
        time.advance(up);
        Arc::new(Self {
            time,
            now: Mutex::default(),
            due: Mutex::default(),
            reads: AtomicUsize::new(0),
        })
    }

    fn set(&self, back: Back) {
        *self.now.lock() = back;
    }

    fn set_after(&self, reads: usize, back: Back) {
        let at = self.reads.load(Ordering::SeqCst) + reads;
        self.due.lock().push((at, back));
    }

    fn read(&self) -> Back {
        let read = self.reads.fetch_add(1, Ordering::SeqCst);
        let mut due = self.due.lock();
        let mut now = self.now.lock();
        due.retain(|&(at, back)| {
            if read >= at {
                *now = back;
            }
            read < at
        });
        *now
    }
}

impl TimeSource for Backing {
    fn wall(&self) -> u64 {
        self.read();
        self.time.wall()
    }

    fn monotonic(&self) -> u64 {
        let back = self.read().monotonic;
        TimeSource::monotonic(&self.time) - back
    }

    fn unslewed(&self) -> u64 {
        let back = self.read().unslewed;
        TimeSource::unslewed(&self.time) - back
    }

    fn awake(&self) -> u64 {
        let back = self.read().awake;
        TimeSource::awake(&self.time) - back
    }
}

fn backed() -> TestResult<(Arc<Backing>, NtpClock<Arc<Backing>>)> {
    let source = Backing::new();
    let servers = counting_trio(vec![Answer::Ahead(0); 3])?;
    let clock = NtpClock::prime_with(patient(servers), source.clone())?;
    Ok((source, clock))
}

fn backed_in_flight(back: Back) -> TestResult<(Arc<Backing>, NtpClock<Arc<Backing>>)> {
    const DELAY: u64 = 10_000_000;
    let source = Backing::new();
    let going_back = source.clone();
    let answers = [Answer::Off(0), Answer::Off(DELAY.cast_signed() / 2)];
    let servers = acting_in_the_second_sync(answers, move || {
        going_back.time.advance(Duration::from_nanos(DELAY));
        going_back.set(back);
    })?;
    let clock = NtpClock::prime_with(patient(servers), source.clone())?;
    Ok((source, clock))
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Gone {
    Monotonic,
    Unslewed,
    Awake,
    All,
}

impl Gone {
    fn back(self, by: u64) -> Back {
        let only = |gone| {
            if self == gone || self == Self::All {
                by
            } else {
                0
            }
        };
        Back {
            monotonic: only(Self::Monotonic),
            unslewed: only(Self::Unslewed),
            awake: only(Self::Awake),
        }
    }

    fn moves_suspended(self) -> bool {
        matches!(self, Self::Monotonic | Self::Awake)
    }
}

const MOMENT_READS: usize = 6;

// A sync reads the schedule's time, then each query two moments, then one
// more moment.
const SYNC_READS: usize = 1 + 3 * 2 * MOMENT_READS + MOMENT_READS;

const BACKS: [u64; 3] = [5_000, 20_000_000, 2 * SECOND];

const GONE: [Gone; 4] = [Gone::Monotonic, Gone::Unslewed, Gone::Awake, Gone::All];

fn every_way_back(mut case: impl FnMut(Gone, u64) -> TestResult) -> TestResult {
    for gone in GONE {
        for by in BACKS {
            case(gone, by)?;
        }
    }
    Ok(())
}

struct Served<'s> {
    source: &'s Backing,
    by: u64,
    earliest: Nanos,
}

impl<'s> Served<'s> {
    fn new(source: &'s Backing, by: u64) -> Self {
        Self {
            source,
            by,
            earliest: Nanos(0),
        }
    }

    fn read(&mut self, clock: &NtpClock<Arc<Backing>>) -> Result<(), ClockFault> {
        let reading = clock.now()?;
        let actual = self.source.time.wall();
        assert!(
            reading.earliest.0 <= actual + self.by && actual <= reading.latest.0 + self.by,
            "{actual} is more than {} from {reading:?}",
            self.by
        );
        assert!(
            reading.earliest >= self.earliest,
            "{reading:?} {:?}",
            self.earliest
        );
        self.earliest = reading.earliest;
        Ok(())
    }
}

fn synced(clock: &NtpClock<Arc<Backing>>) -> Result<(), ClockFault> {
    match clock.resync() {
        Err(ClockError::Fault(fault)) => Err(fault),
        other => {
            assert!(other.is_ok(), "{other:?}");
            Ok(())
        }
    }
}

#[test]
fn a_source_going_back_within_a_moment_never_passes_the_bounds() -> TestResult {
    every_way_back(|gone, by| {
        for read in 0..MOMENT_READS {
            for recovers in [false, true] {
                let (source, clock) = backed()?;
                let mut served = Served::new(&source, by);
                source.time.advance(Duration::from_secs(1));
                assert_eq!(served.read(&clock), Ok(()));
                source.set_after(read, gone.back(by));
                if recovers {
                    source.set_after(read + 1, Back::default());
                }
                let during = served.read(&clock);
                source.set(Back::default());
                let after = served.read(&clock);
                assert_eq!(after, Ok(()), "{gone:?} {by} {read} {during:?}");
            }
        }
        Ok(())
    })
}

#[test]
fn a_source_gone_back_since_the_sample_faults_or_stays_within_that() -> TestResult {
    every_way_back(|gone, by| {
        for read_before in [false, true] {
            let (source, clock) = backed()?;
            let mut served = Served::new(&source, by);
            source.time.advance(Duration::from_secs(1));
            if read_before {
                assert_eq!(served.read(&clock), Ok(()));
            }
            source.set(gone.back(by));
            let during = served.read(&clock);
            let expected = match gone {
                // A suspend that didn't happen, however small the step.
                _ if gone.moves_suspended() => Some(ClockFault::Unsynchronized),
                Gone::All if by > 10_000_000 => Some(ClockFault::Jumped {
                    by: by.min(SECOND).cast_signed(),
                }),
                Gone::Unslewed if by > SECOND && read_before => {
                    Some(ClockFault::Regressed { by: 999_499_749 })
                }
                _ => None,
            };
            assert_eq!(during.err(), expected, "{gone:?} {by} {read_before}");
            source.set(Back::default());
            assert_eq!(served.read(&clock), Ok(()), "{gone:?} {by}");
        }
        Ok(())
    })
}

#[derive(Clone, Copy, Debug)]
enum During {
    BeforeRequests,
    InFlight,
    BeforeAt,
}

#[test]
fn a_source_going_back_during_a_sync_faults_or_stays_within_that() -> TestResult {
    every_way_back(|gone, by| {
        for during in [During::BeforeRequests, During::InFlight, During::BeforeAt] {
            let back = gone.back(by);
            let (source, clock) = match during {
                During::InFlight => backed_in_flight(back)?,
                _ => backed()?,
            };
            let mut served = Served::new(&source, by);
            source.time.advance(Duration::from_secs(64));
            assert_eq!(served.read(&clock), Ok(()));
            match during {
                During::BeforeRequests => source.set_after(1, back),
                During::BeforeAt => source.set_after(SYNC_READS - MOMENT_READS, back),
                During::InFlight => {}
            }
            let expected = match gone {
                // Every moment of the sample is taken after it, as between
                // syncs.
                _ if gone.moves_suspended() && matches!(during, During::BeforeRequests) => Ok(()),
                _ if gone.moves_suspended() => Err(ClockFault::Unsynchronized),
                Gone::Unslewed if by > SECOND => Err(ClockFault::Drifted),
                _ => Ok(()),
            };
            let before = source.reads.load(Ordering::SeqCst);
            assert_eq!(synced(&clock), expected, "{gone:?} {by} {during:?}");
            let reads = source.reads.load(Ordering::SeqCst) - before;
            assert_eq!(reads, SYNC_READS, "{gone:?} {by} {during:?}");
            assert_eq!(served.read(&clock), expected, "{gone:?} {by} {during:?}");
        }
        Ok(())
    })
}

#[test]
fn a_source_gone_back_between_syncs_faults_or_stays_within_that() -> TestResult {
    every_way_back(|gone, by| {
        for gap in [1, 64] {
            let (source, clock) = backed()?;
            let mut served = Served::new(&source, by);
            source.time.advance(Duration::from_secs(gap));
            source.set(gone.back(by));
            let drifted = gone == Gone::Unslewed && by > SECOND;
            let expected = if drifted {
                Err(ClockFault::Drifted)
            } else {
                Ok(())
            };
            assert_eq!(synced(&clock), expected, "{gone:?} {by} {gap}");
            let during = served.read(&clock);
            // After a short gap the one drifted pair can't be measured.
            if !drifted || gap == 1 {
                assert_eq!(during, Ok(()), "{gone:?} {by} {gap}");
            }
            source.set(Back::default());
            let after = served.read(&clock).err();
            let expected = match gone {
                _ if gone.moves_suspended() => Some(ClockFault::Unsynchronized),
                Gone::All if by > 10_000_000 => Some(ClockFault::Jumped {
                    by: -by.cast_signed(),
                }),
                Gone::Unslewed if drifted && gap > 1 => Some(ClockFault::Drifted),
                _ => None,
            };
            assert_eq!(after, expected, "{gone:?} {by} {gap}");
        }
        Ok(())
    })
}

#[test]
#[ignore = "fails: a source whose unslewed clock goes back is trusted, #97"]
fn a_reading_holds_actual_time_when_the_unslewed_clock_goes_back() -> TestResult {
    let (source, clock) = backed()?;
    source.time.advance(Duration::from_secs(1));
    source.set(Gone::Unslewed.back(20_000_000));
    if let Ok(reading) = clock.now() {
        let actual = source.time.wall();
        assert!(
            reading.earliest.0 <= actual && actual <= reading.latest.0,
            "{actual} not in {reading:?}"
        );
    }
    Ok(())
}
