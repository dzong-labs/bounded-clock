//! Each clock against its contract, with NTP servers simulated on the
//! loopback interface.

use std::{
    future::Future,
    net::{SocketAddr, UdpSocket},
    pin::Pin,
    sync::{
        Arc, Barrier, Mutex,
        atomic::{AtomicBool, AtomicUsize, Ordering},
        mpsc,
    },
    task::{Context, Poll, Waker},
    thread,
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};

use bounded_clock::{Clock, ClockFault, Nanos, Reading};
use bounded_clock::{
    ClockError, DevClock, FaultCounts, Leap, ManualClock, ManualTime, NtpClock, Refresh, Servers,
    SystemClock, TimeSource,
};
use tokio::time::timeout;

const SECOND: u64 = 1_000_000_000;

fn wall() -> u64 {
    let since = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    u64::try_from(since.as_nanos()).unwrap()
}

fn at(earliest: u64, latest: u64) -> Reading {
    Reading {
        earliest: Nanos(earliest),
        latest: Nanos(latest),
    }
}

/// An NTP server that answers one request per entry in `ahead`, each time
/// that many seconds ahead of the client, with a root dispersion of 10 ms.
fn server(address: &str, ahead: Vec<u32>) -> SocketAddr {
    let socket = UdpSocket::bind(address).unwrap();
    let address = socket.local_addr().unwrap();
    thread::spawn(move || {
        for seconds in ahead {
            let mut request = [0; 48];
            let (_, client) = socket.recv_from(&mut request).unwrap();
            let sent = u64::from_be_bytes(request[40..48].try_into().unwrap());
            let now = sent.wrapping_add(u64::from(seconds) << 32).to_be_bytes();
            let mut reply = [0; 48];
            reply[0] = 0x24;
            reply[1] = 2;
            // 10 ms of root dispersion, in 16.16 fixed-point seconds.
            reply[8..12].copy_from_slice(&655u32.to_be_bytes());
            reply[24..32].copy_from_slice(&request[40..48]);
            reply[32..40].copy_from_slice(&now);
            reply[40..48].copy_from_slice(&now);
            socket.send_to(&reply, client).unwrap();
        }
    });
    address
}

/// What a counting server answers, one request at a time.
#[derive(Clone, Copy)]
enum Answer {
    /// That many seconds ahead of the client.
    Ahead(i32),
    /// Kiss-o'-Death with this code.
    Kiss(&'static [u8; 4]),
    /// In step with the client, announcing this leap indicator.
    Leap(u8),
}

/// A server that gives `answers` in order and then stays silent, counting
/// every request it receives.
fn counting(answers: Vec<Answer>) -> (SocketAddr, Arc<AtomicUsize>) {
    let socket = UdpSocket::bind("127.0.0.1:0").unwrap();
    let address = socket.local_addr().unwrap();
    let asked = Arc::new(AtomicUsize::new(0));
    let count = asked.clone();
    thread::spawn(move || {
        let mut answers = answers.into_iter();
        loop {
            let mut request = [0; 48];
            let (_, client) = socket.recv_from(&mut request).unwrap();
            count.fetch_add(1, Ordering::SeqCst);
            let Some(answer) = answers.next() else {
                continue;
            };
            socket.send_to(&reply(&request, answer), client).unwrap();
        }
    });
    (address, asked)
}

/// The reply that gives `answer` to `request`, with a root dispersion of
/// 10 ms.
fn reply(request: &[u8; 48], answer: Answer) -> [u8; 48] {
    let sent = u64::from_be_bytes(request[40..48].try_into().unwrap());
    let mut reply = [0; 48];
    reply[0] = 0x24;
    reply[1] = 2;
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
    }
    reply[32..40].copy_from_slice(&now.to_be_bytes());
    reply[40..48].copy_from_slice(&now.to_be_bytes());
    reply
}

/// Three servers in step with the client that each hold their answer until
/// all three have been asked, so only a client that asks them at once
/// hears from any of them.
fn gathered() -> Vec<SocketAddr> {
    let asked = Arc::new(Barrier::new(3));
    (0..3)
        .map(|_| {
            let socket = UdpSocket::bind("127.0.0.1:0").unwrap();
            let address = socket.local_addr().unwrap();
            let asked = asked.clone();
            thread::spawn(move || {
                let mut request = [0; 48];
                let (_, client) = socket.recv_from(&mut request).unwrap();
                asked.wait();
                let answer = reply(&request, Answer::Ahead(0));
                socket.send_to(&answer, client).unwrap();
            });
            address
        })
        .collect()
}

fn asked(count: &AtomicUsize) -> usize {
    count.load(Ordering::SeqCst)
}

/// Three servers like [`server`], the fewest a sync takes.
fn trio(address: &str, ahead: Vec<u32>) -> Vec<SocketAddr> {
    (0..3).map(|_| server(address, ahead.clone())).collect()
}

/// Three counting servers giving the same answers.
fn counting_trio(answers: Vec<Answer>) -> Vec<SocketAddr> {
    (0..3).map(|_| counting(answers.clone()).0).collect()
}

/// A server that never answers.
fn silent() -> (UdpSocket, SocketAddr) {
    let socket = UdpSocket::bind("127.0.0.1:0").unwrap();
    let address = socket.local_addr().unwrap();
    (socket, address)
}

/// The servers' root dispersion, 655/65536 s, in nanoseconds.
const DISPERSION: u64 = 9_994_506;

/// Whether `clock` reads true time as the system clock plus `ahead`
/// seconds, within a bound of the servers' dispersion plus half the
/// loopback round trip.
fn reads_ahead(clock: &impl Clock, ahead: u64) {
    let before = wall() + ahead * SECOND;
    let now = clock.now().unwrap();
    let after = wall() + ahead * SECOND;
    assert!(now.earliest.0 <= after && before <= now.latest.0, "{now:?}");
    let width = now.width();
    assert!(width >= 2 * DISPERSION, "{width}");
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
async fn a_dev_clock_wait_moves_the_counter_past_the_time() {
    let clock = DevClock::default();
    clock.wait(Nanos(9)).await.unwrap();
    assert_eq!(clock.now(), Ok(at(10, 10)));
    clock.wait(Nanos(3)).await.unwrap();
    assert_eq!(clock.now(), Ok(at(11, 11)));
}

/// Polls `wait` once, so a test sees whether it has ended without waiting.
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
fn an_ntp_clock_reads_the_servers_time() {
    let clock = NtpClock::sync(Servers::new(trio("127.0.0.1:0", vec![3]))).unwrap();
    reads_ahead(&clock, 3);
}

#[test]
fn an_ntp_clock_reaches_a_server_over_ipv6() {
    if UdpSocket::bind("[::1]:0").is_ok() {
        let clock = NtpClock::sync(Servers::new(trio("[::1]:0", vec![0]))).unwrap();
        reads_ahead(&clock, 0);
    }
}

#[test]
fn servers_that_disagree_fail_the_sync() {
    let servers = [
        server("127.0.0.1:0", vec![0]),
        server("127.0.0.1:0", vec![100]),
        server("127.0.0.1:0", vec![200]),
    ];
    assert!(matches!(
        NtpClock::sync(Servers::new(servers)),
        Err(ClockError::Disagree)
    ));
}

#[test]
fn a_server_that_doesnt_answer_is_skipped() {
    let (_socket, quiet) = silent();
    let clock = NtpClock::sync(Servers::new(
        [vec![quiet], trio("127.0.0.1:0", vec![2])].concat(),
    ))
    .unwrap();
    reads_ahead(&clock, 2);
}

#[test]
fn a_sync_with_no_answer_fails() {
    let (_socket, quiet) = silent();
    assert!(matches!(
        NtpClock::sync(Servers::new([quiet])),
        Err(ClockError::Io(_))
    ));
    let none: [&str; 0] = [];
    assert!(matches!(
        NtpClock::sync(Servers::new(none)),
        Err(ClockError::NoServers)
    ));
}

#[test]
fn a_resync_adds_to_the_window_and_a_failed_one_keeps_it() {
    let clock = NtpClock::sync(Servers::new(trio("127.0.0.1:0", vec![3, 3]))).unwrap();
    reads_ahead(&clock, 3);
    clock.resync().unwrap();
    reads_ahead(&clock, 3);
    assert!(matches!(clock.resync(), Err(ClockError::Io(_))));
    reads_ahead(&clock, 3);
}

#[test]
fn a_resync_that_disagrees_is_a_drift_and_starts_the_window_over() {
    let clock = NtpClock::sync(Servers::new(trio("127.0.0.1:0", vec![0, 50]))).unwrap();
    reads_ahead(&clock, 0);
    assert!(matches!(
        clock.resync(),
        Err(ClockError::Fault(ClockFault::Drifted))
    ));
    reads_ahead(&clock, 50);
}

#[tokio::test]
async fn an_ntp_clock_waits_until_earliest_passes() {
    let clock = NtpClock::sync(Servers::new(trio("127.0.0.1:0", vec![0]))).unwrap();
    let stamped = clock.now().unwrap();
    timeout(Duration::from_secs(5), clock.wait(stamped.latest))
        .await
        .unwrap()
        .unwrap();
    assert!(clock.now().unwrap().earliest > stamped.latest);
}

#[tokio::test]
async fn the_system_clock_reads_true_time_and_waits_it_out() {
    // A server in step with the system clock, for a platform without a
    // bound of its own.
    let clock = SystemClock::detect(Servers::new(trio("127.0.0.1:0", vec![0]))).unwrap();
    let before = wall();
    let now = clock.now().unwrap();
    assert!(
        now.earliest.0 <= wall() && before <= now.latest.0,
        "{now:?}"
    );
    timeout(Duration::from_secs(5), clock.wait(now.latest))
        .await
        .unwrap()
        .unwrap();
    assert!(clock.now().unwrap().earliest > now.latest);
}

#[test]
fn a_system_clock_over_ntp_refreshes_with_a_new_sample() {
    let ntp = NtpClock::sync(Servers::new(trio("127.0.0.1:0", vec![0, 50]))).unwrap();
    let clock = SystemClock::Ntp(ntp);
    reads_ahead(&clock, 0);
    assert!(matches!(
        clock.refresh(),
        Err(ClockError::Fault(ClockFault::Drifted))
    ));
    reads_ahead(&clock, 50);
}

#[test]
fn a_system_clock_refresh_keeps_it_reading() {
    let clock = SystemClock::detect(Servers::new(trio("127.0.0.1:0", vec![0, 0]))).unwrap();
    clock.refresh().unwrap();
    let before = wall();
    let now = clock.now().unwrap();
    assert!(
        now.earliest.0 <= wall() && before <= now.latest.0,
        "{now:?}"
    );
}

#[test]
fn an_ntp_clock_reads_its_time_source() {
    let start = wall();
    let time = Arc::new(ManualTime::new(start));
    let clock =
        NtpClock::sync_with(Servers::new(trio("127.0.0.1:0", vec![3])), time.clone()).unwrap();
    let reading = |clock: &NtpClock<Arc<ManualTime>>| {
        let now = clock.now().unwrap();
        (now.earliest.0 + now.latest.0) / 2
    };
    // NTP's fixed-point timestamps cost up to a nanosecond.
    assert!(reading(&clock).abs_diff(start + 3 * SECOND) <= 1);
    // Time stood still through the sync, so no round trip widens the bound
    // past the servers' dispersion.
    let now = clock.now().unwrap();
    assert_eq!(now.width(), 2 * DISPERSION);
    time.advance(Duration::from_secs(1));
    assert!(reading(&clock).abs_diff(start + 4 * SECOND) <= 1);
}

#[test]
fn a_small_step_either_way_widens_the_reading_by_its_size() {
    for by in [5_000_000, -5_000_000] {
        let (time, clock) = driven(1);
        let before = clock.now().unwrap();
        time.step(by);
        let after = clock.now().unwrap();
        // True time follows the monotonic clock, so the reading stays put
        // and widens by 5 ms on each side.
        assert_eq!(after.earliest.0, before.earliest.0 - 5_000_000);
        assert_eq!(after.latest.0, before.latest.0 + 5_000_000);
    }
}

/// An NTP clock on clocks a test drives, synced to a server in step with
/// true time that answers `answers` times.
fn driven(answers: usize) -> (Arc<ManualTime>, NtpClock<Arc<ManualTime>>) {
    let time = Arc::new(ManualTime::new(wall()));
    let servers = trio("127.0.0.1:0", vec![0; answers]);
    let clock = NtpClock::sync_with(Servers::new(servers), time.clone()).unwrap();
    (time, clock)
}

#[test]
fn a_step_either_way_faults_the_clock_until_a_resync() {
    for by in [20_000_000, -20_000_000] {
        let (time, clock) = driven(2);
        time.step(by);
        assert_eq!(clock.now(), Err(ClockFault::Jumped { by }));
        clock.resync().unwrap();
        assert!(clock.now().is_ok());
    }
}

#[test]
fn a_suspend_the_monotonic_clock_misses_is_a_jump() {
    let (time, clock) = driven(2);
    // The system clock catches up after a minute asleep; a monotonic clock
    // that stopped during the suspend didn't count it.
    time.step(60_000_000_000);
    assert_eq!(clock.now(), Err(ClockFault::Jumped { by: 60_000_000_000 }));
    clock.resync().unwrap();
    assert!(clock.now().is_ok());
}

#[test]
fn a_suspend_the_monotonic_clock_counts_widens_the_bound() {
    let (time, clock) = driven(1);
    let before = clock.now().unwrap();
    time.advance(Duration::from_secs(60));
    let after = clock.now().unwrap();
    // A minute of drift at 500 ppm is 30 ms each side.
    assert_eq!(after.width() - before.width(), 60_000_000);
    // The server is in step with the system clock, which is true time.
    assert!(after.earliest.0 <= time.wall() && time.wall() <= after.latest.0);
}

#[test]
fn a_failed_resync_leaves_the_bound_growing_from_each_sample() {
    let (time, clock) = driven(1);
    let before = clock.now().unwrap().width();
    time.advance(Duration::from_secs(10));
    assert!(matches!(clock.resync(), Err(ClockError::Io(_))));
    // Ten seconds of drift since the sample: 5 ms each side.
    assert_eq!(clock.now().unwrap().width() - before, 10_000_000);
}

#[tokio::test]
async fn a_long_outage_refuses_waits_instead_of_hanging_them() {
    let (time, clock) = driven(1);
    let stamped = clock.now().unwrap();
    // 35 minutes without a sample: drift alone passes a one-second bound.
    time.advance(Duration::from_secs(35 * 60));
    assert_eq!(clock.now(), Err(ClockFault::Unsynchronized));
    let wait = timeout(Duration::from_secs(1), clock.wait(stamped.latest)).await;
    assert_eq!(wait.unwrap(), Err(ClockFault::Unsynchronized));
    assert!(matches!(clock.resync(), Err(ClockError::Io(_))));
    assert_eq!(clock.now(), Err(ClockFault::Unsynchronized));
}

#[test]
fn a_falseticker_is_outvoted_and_named() {
    let honest = (0..3).map(|_| counting(vec![Answer::Ahead(0)]).0);
    let (wrong, _) = counting(vec![Answer::Ahead(100)]);
    let servers: Vec<_> = honest.chain([wrong]).collect();
    let clock = NtpClock::sync(Servers::new(servers)).unwrap();
    reads_ahead(&clock, 0);
    assert_eq!(clock.last_sync().falsetickers, vec![wrong.to_string()]);
}

#[test]
fn two_wrong_servers_of_four_fail_the_sync() {
    let servers: Vec<_> = [0, 0, 100, -100]
        .into_iter()
        .map(|ahead| counting(vec![Answer::Ahead(ahead)]).0)
        .collect();
    assert!(matches!(
        NtpClock::sync(Servers::new(servers)),
        Err(ClockError::Disagree)
    ));
}

#[test]
fn a_sync_asks_every_server_at_once() {
    // Asked one after another, the first would wait out its timeout for
    // the others, and the sync would have one answer.
    let clock = NtpClock::sync(Servers::new(gathered())).unwrap();
    assert!(clock.last_sync().unanswered.is_empty());
    reads_ahead(&clock, 0);
}

#[test]
fn a_rate_kiss_holds_the_server_off_for_twice_the_poll() {
    let time = Arc::new(ManualTime::new(wall()));
    let (kisser, kissed) = counting(vec![
        Answer::Kiss(b"RATE"),
        Answer::Ahead(0),
        Answer::Ahead(0),
        Answer::Ahead(0),
    ]);
    let honest = counting_trio(vec![Answer::Ahead(0); 7]);
    let servers: Vec<_> = [kisser].into_iter().chain(honest).collect();
    let clock = NtpClock::sync_with(Servers::new(servers), time.clone()).unwrap();
    assert_eq!(
        clock.last_sync().kissed,
        vec![(kisser.to_string(), *b"RATE")]
    );
    clock.resync().unwrap();
    assert_eq!(asked(&kissed), 1);
    time.advance(Duration::from_secs(127));
    clock.resync().unwrap();
    assert_eq!(asked(&kissed), 1);
    time.advance(Duration::from_secs(1));
    clock.resync().unwrap();
    assert_eq!(asked(&kissed), 2);
    assert!(clock.last_sync().kissed.is_empty());
    // That ask held the server for the raised poll again, but its answer
    // halved the poll back to 64 s: a spoofed RATE wears off.
    time.advance(Duration::from_secs(127));
    clock.resync().unwrap();
    assert_eq!(asked(&kissed), 2);
    time.advance(Duration::from_secs(1));
    clock.resync().unwrap();
    assert_eq!(asked(&kissed), 3);
    clock.resync().unwrap();
    assert_eq!(asked(&kissed), 4);
}

#[test]
fn a_deny_kiss_holds_the_server_for_1024_seconds() {
    let time = Arc::new(ManualTime::new(wall()));
    let (denier, denied) = counting(vec![Answer::Kiss(b"DENY"), Answer::Ahead(0)]);
    let honest = counting_trio(vec![Answer::Ahead(0); 3]);
    let servers = [vec![denier], honest].concat();
    let clock = NtpClock::sync_with(Servers::new(servers), time.clone()).unwrap();
    assert_eq!(clock.last_sync().denied, vec![denier.to_string()]);
    time.advance(Duration::from_secs(1_023));
    clock.resync().unwrap();
    assert_eq!(asked(&denied), 1);
    // A denied server is listed on every sync while it is held.
    assert_eq!(clock.last_sync().denied, vec![denier.to_string()]);
    assert!(clock.last_sync().kissed.is_empty());
    assert!(clock.last_sync().overridden.is_empty());
    // Kisses aren't authenticated, so the hold ends, and an answer clears it.
    time.advance(Duration::from_secs(1));
    clock.resync().unwrap();
    assert_eq!(asked(&denied), 2);
    assert!(clock.last_sync().denied.is_empty());
    let (alone, _) = counting(vec![Answer::Kiss(b"DENY")]);
    assert!(matches!(
        NtpClock::sync(Servers::new([alone])),
        Err(ClockError::Kiss(code)) if &code == b"DENY"
    ));
}

#[test]
fn kisses_that_would_break_quorum_are_overridden() {
    let time = Arc::new(ManualTime::new(wall()));
    let servers = counting_trio(vec![
        Answer::Ahead(0),
        Answer::Kiss(b"DENY"),
        Answer::Ahead(0),
    ]);
    let clock = NtpClock::sync_with(Servers::new(servers.clone()), time.clone()).unwrap();
    assert!(matches!(clock.resync(), Err(ClockError::Kiss(code)) if &code == b"DENY"));
    // All three are held, so honoring them would leave none: all are asked.
    clock.resync().unwrap();
    let names: Vec<_> = servers.iter().map(SocketAddr::to_string).collect();
    assert_eq!(clock.last_sync().overridden, names);
    assert!(clock.last_sync().denied.is_empty());
}

#[test]
fn only_as_many_kisses_as_quorum_needs_are_overridden_soonest_first() {
    let time = Arc::new(ManualTime::new(wall()));
    let (first, _) = counting(vec![Answer::Kiss(b"RATE"), Answer::Ahead(0)]);
    let (second, asked_second) = counting(vec![Answer::Ahead(0), Answer::Kiss(b"RATE")]);
    let honest = (0..2).map(|_| counting(vec![Answer::Ahead(0); 3]).0);
    let servers: Vec<_> = [first, second].into_iter().chain(honest).collect();
    let clock = NtpClock::sync_with(Servers::new(servers), time.clone()).unwrap();
    time.advance(Duration::from_secs(1));
    // The second server kisses too, leaving two answers.
    assert!(matches!(
        clock.resync(),
        Err(ClockError::TooFewAnswers { answered: 2 })
    ));
    // Two are askable, so one held server is asked: the one whose hold
    // ends first.
    clock.resync().unwrap();
    assert_eq!(clock.last_sync().overridden, vec![first.to_string()]);
    assert_eq!(asked(&asked_second), 2);
}

#[test]
fn a_kiss_that_leaves_quorum_is_honored() {
    let time = Arc::new(ManualTime::new(wall()));
    let (kisser, kissed) = counting(vec![Answer::Kiss(b"RATE")]);
    let honest = counting_trio(vec![Answer::Ahead(0); 2]);
    let servers = [vec![kisser], honest].concat();
    let clock = NtpClock::sync_with(Servers::new(servers), time.clone()).unwrap();
    clock.resync().unwrap();
    assert_eq!(asked(&kissed), 1);
    assert!(clock.last_sync().overridden.is_empty());
}

#[test]
fn a_name_is_resolved_again_on_every_sync() {
    let (first, asked_first) = counting(vec![Answer::Ahead(0)]);
    let (second, asked_second) = counting(vec![Answer::Ahead(0)]);
    let others = counting_trio(vec![Answer::Ahead(0); 2]);
    let address = Arc::new(Mutex::new(first));
    let resolving = address.clone();
    let servers = Servers::new(["moving.test:123", "b.test:123", "c.test:123"]).resolving_with(
        move |name: &str| {
            Ok(vec![match name {
                "moving.test:123" => *resolving.lock().unwrap(),
                "b.test:123" => others[0],
                _ => others[1],
            }])
        },
    );
    let clock = NtpClock::sync(servers).unwrap();
    *address.lock().unwrap() = second;
    clock.resync().unwrap();
    assert_eq!((asked(&asked_first), asked(&asked_second)), (1, 1));
}

#[test]
fn a_failed_resync_reports_what_it_found() {
    let servers = counting_trio(vec![Answer::Ahead(0)]);
    let clock = NtpClock::sync(Servers::new(servers.clone())).unwrap();
    assert!(clock.last_sync().unanswered.is_empty());
    assert!(matches!(clock.resync(), Err(ClockError::Io(_))));
    let names: Vec<_> = servers.iter().map(SocketAddr::to_string).collect();
    assert_eq!(clock.last_sync().unanswered, names);
}

#[test]
fn a_leap_second_a_server_announces_is_noted() {
    for (indicator, leap) in [(0, None), (1, Some(Leap::Insert)), (2, Some(Leap::Delete))] {
        let servers = counting_trio(vec![Answer::Leap(indicator)]);
        let clock = NtpClock::sync(Servers::new(servers)).unwrap();
        assert_eq!(clock.last_sync().leap, leap);
    }
}

#[test]
fn a_refresh_takes_a_sample_from_the_servers() {
    let ntp = NtpClock::sync(Servers::new(trio("127.0.0.1:0", vec![0, 50]))).unwrap();
    assert!(matches!(
        Refresh::refresh(&ntp),
        Err(ClockError::Fault(ClockFault::Drifted))
    ));
    reads_ahead(&ntp, 50);
    let ntp = NtpClock::sync(Servers::new(trio("127.0.0.1:0", vec![0, 50]))).unwrap();
    let system = SystemClock::Ntp(ntp);
    assert!(matches!(
        Refresh::refresh(&system),
        Err(ClockError::Fault(ClockFault::Drifted))
    ));
    reads_ahead(&system, 50);
}

#[test]
fn two_of_three_agreeing_servers_pass_the_sync() {
    let honest = counting_trio(vec![Answer::Ahead(0)]);
    let (wrong, _) = counting(vec![Answer::Ahead(100)]);
    let clock = NtpClock::sync(Servers::new([honest[0], honest[1], wrong])).unwrap();
    reads_ahead(&clock, 0);
    assert_eq!(clock.last_sync().falsetickers, vec![wrong.to_string()]);
}

#[test]
fn fewer_than_three_answers_fail_the_sync_and_are_reported() {
    let (_quiet, unreachable) = silent();
    let two = [
        counting(vec![Answer::Ahead(0)]).0,
        unreachable,
        counting(vec![Answer::Ahead(0)]).0,
    ];
    assert!(matches!(
        NtpClock::sync(Servers::new(two)),
        Err(ClockError::TooFewAnswers { answered: 2 })
    ));
    // Four servers, two of them gone by the resync: the two that agree
    // aren't enough, and the window stays as it was.
    let staying = counting_trio(vec![Answer::Ahead(0); 2]);
    let (leaving, _) = counting(vec![Answer::Ahead(0)]);
    let servers = [staying[0], staying[1], leaving, unreachable];
    let clock = NtpClock::sync(Servers::new(servers)).unwrap();
    let before = clock.now().unwrap();
    assert!(matches!(
        clock.resync(),
        Err(ClockError::TooFewAnswers { answered: 2 })
    ));
    assert_eq!(
        clock.last_sync().unanswered,
        vec![leaving.to_string(), unreachable.to_string()]
    );
    let after = clock.now().unwrap();
    assert!(after.width() >= before.width());
    assert_eq!(
        ClockError::TooFewAnswers { answered: 2 }.to_string(),
        "2 of the NTP servers answered; a sync needs 3"
    );
}

#[test]
fn a_status_reports_the_clock_without_counting_or_disturbing_it() {
    let (time, clock) = driven(3);
    let status = clock.status();
    // No round trip on frozen clocks: twice the 9.99 ms root dispersion.
    assert_eq!(status.width, Some(19_989_012));
    assert_eq!(status.fault, None);
    assert_eq!(status.faults, FaultCounts::default());
    assert_eq!(status.since_sample, Some(Duration::ZERO));
    assert_eq!(status.failed_syncs, 0);
    assert_eq!(status.drift.map(|drift| drift.allowance), Some(500_000));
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
    clock.resync().unwrap();
    clock.resync().unwrap();
    assert!(matches!(clock.resync(), Err(ClockError::Io(_))));
    assert_eq!(clock.status().failed_syncs, 1);
}

#[test]
fn a_drift_found_by_a_resync_is_counted() {
    let clock = NtpClock::sync(Servers::new(trio("127.0.0.1:0", vec![0, 50]))).unwrap();
    assert!(clock.resync().is_err());
    let status = clock.status();
    assert_eq!((status.faults.drifted, status.failed_syncs), (1, 0));
    let system =
        SystemClock::Ntp(NtpClock::sync(Servers::new(trio("127.0.0.1:0", vec![0]))).unwrap());
    assert_eq!(system.status().fault, None);
}

/// An address nothing listens on: a socket bound, then closed.
fn closed() -> SocketAddr {
    UdpSocket::bind("127.0.0.1:0")
        .unwrap()
        .local_addr()
        .unwrap()
}

#[test]
fn an_address_that_refuses_gives_way_to_the_next() {
    let good = counting_trio(vec![Answer::Ahead(0)]);
    let refusing = closed();
    let names = ["a.test:123", "b.test:123", "c.test:123"];
    let servers = Servers::new(names).resolving_with(move |name: &str| {
        let at = usize::from(name.as_bytes()[0] - b'a');
        Ok(vec![refusing, good[at]])
    });
    let clock = NtpClock::sync(servers).unwrap();
    assert!(clock.last_sync().unanswered.is_empty());
}

#[test]
fn a_slow_resolver_leaves_its_server_unanswered_in_time() {
    let good = counting_trio(vec![Answer::Ahead(0)]);
    let names = ["a.test:123", "b.test:123", "c.test:123", "slow.test:123"];
    // The slow lookup holds until the test lets it go, or for 5 s, five
    // times the query's deadline, should the sync wait on it.
    let (release, released) = mpsc::channel::<()>();
    let released = Mutex::new(released);
    let finished = Arc::new(AtomicBool::new(false));
    let done = finished.clone();
    let servers = Servers::new(names).resolving_with(move |name: &str| {
        if name == "slow.test:123" {
            let _ = released
                .lock()
                .unwrap()
                .recv_timeout(Duration::from_secs(5));
            done.store(true, Ordering::SeqCst);
        }
        let at = usize::from(name.as_bytes()[0] - b'a') % 3;
        Ok(vec![good[at]])
    });
    let clock = NtpClock::sync(servers).unwrap();
    // The sync ended while the lookup was still running.
    assert!(!finished.load(Ordering::SeqCst));
    assert_eq!(
        clock.last_sync().unanswered,
        vec!["slow.test:123".to_owned()]
    );
    drop(release);
}

#[test]
fn a_silent_address_gives_the_next_its_share_of_the_time() {
    let good = counting_trio(vec![Answer::Ahead(0)]);
    let (_quiet, silent_address) = silent();
    let names = ["a.test:123", "b.test:123", "c.test:123"];
    let servers = Servers::new(names).resolving_with(move |name: &str| {
        let at = usize::from(name.as_bytes()[0] - b'a');
        Ok(vec![silent_address, good[at]])
    });
    // Half the second waiting on the silent address, then the good one.
    let clock = NtpClock::sync(servers).unwrap();
    assert!(clock.last_sync().unanswered.is_empty());
}

#[test]
fn a_dev_clock_stops_at_the_end_of_time() {
    let clock = DevClock::starting_after(Nanos(u64::MAX - 1));
    assert_eq!(clock.now(), Ok(at(u64::MAX, u64::MAX)));
    assert_eq!(clock.now(), Ok(at(u64::MAX, u64::MAX)));
}

#[tokio::test]
async fn a_dev_clock_wait_until_the_end_of_time_stops_it_there() {
    let clock = DevClock::default();
    clock.wait(Nanos(u64::MAX)).await.unwrap();
    assert_eq!(clock.now(), Ok(at(u64::MAX, u64::MAX)));
}

/// A server that answers each request with two stray datagrams, one not a
/// server's reply and one answering another request, then the reply.
fn straying() -> SocketAddr {
    let socket = UdpSocket::bind("127.0.0.1:0").unwrap();
    let address = socket.local_addr().unwrap();
    thread::spawn(move || {
        loop {
            let mut request = [0; 48];
            let (_, client) = socket.recv_from(&mut request).unwrap();
            let mut client_packet = reply(&request, Answer::Ahead(0));
            client_packet[0] = 0x23;
            socket.send_to(&client_packet, client).unwrap();
            let mut other = request;
            other[47] ^= 1;
            socket
                .send_to(&reply(&other, Answer::Ahead(0)), client)
                .unwrap();
            socket
                .send_to(&reply(&request, Answer::Ahead(0)), client)
                .unwrap();
        }
    });
    address
}

#[test]
fn stray_datagrams_before_a_reply_are_skipped() {
    let servers: Vec<_> = (0..3).map(|_| straying()).collect();
    let clock = NtpClock::sync(Servers::new(servers)).unwrap();
    assert!(clock.last_sync().unanswered.is_empty());
    reads_ahead(&clock, 0);
}

/// A server in step with true time that holds its request until the
/// servers counting into `others` have each been asked, or five seconds
/// have passed, then steps the
/// client's system clock `by` nanoseconds, as a time service might, and
/// answers.
fn stepping(time: Arc<ManualTime>, by: i64, others: Vec<Arc<AtomicUsize>>) -> SocketAddr {
    let socket = UdpSocket::bind("127.0.0.1:0").unwrap();
    let address = socket.local_addr().unwrap();
    thread::spawn(move || {
        let mut request = [0; 48];
        let (_, client) = socket.recv_from(&mut request).unwrap();
        let deadline = Instant::now() + Duration::from_secs(5);
        while others.iter().any(|count| asked(count) == 0) && Instant::now() < deadline {
            thread::yield_now();
        }
        time.step(by);
        let _ = socket.send_to(&reply(&request, Answer::Ahead(0)), client);
    });
    address
}

#[test]
fn a_step_during_a_sync_moves_true_time_with_the_monotonic_clock() {
    for by in [50_000_000, -50_000_000] {
        let truth = wall();
        let time = Arc::new(ManualTime::new(truth));
        // Two servers are asked before the step, and the third answers
        // after it: the step falls between their requests and the sample,
        // and between the third's request and its reply.
        let (first, first_asked) = counting(vec![Answer::Ahead(0)]);
        let (second, second_asked) = counting(vec![Answer::Ahead(0)]);
        let third = stepping(time.clone(), by, vec![first_asked, second_asked]);
        let servers = vec![first, second, third];
        let clock = NtpClock::sync_with(Servers::new(servers), time.clone()).unwrap();
        assert_eq!(time.wall(), truth.wrapping_add_signed(by));
        let now = clock.now().unwrap();
        assert!(
            now.earliest.0 <= truth && truth <= now.latest.0,
            "{by}: {now:?}"
        );
        assert!(now.width() <= 2 * DISPERSION, "{by}: {now:?}");
    }
}

/// 2027-01-01T00:00:00Z, the end of a month, when a leap second may fall.
const MONTH_END: u64 = 1_798_761_600 * SECOND;

#[test]
fn a_clock_wont_read_past_an_announced_leap_second_until_it_resyncs() {
    for indicator in [1, 2] {
        let time = Arc::new(ManualTime::new(MONTH_END - 2 * SECOND));
        let servers = counting_trio(vec![Answer::Leap(indicator), Answer::Ahead(0)]);
        let clock = NtpClock::sync_with(Servers::new(servers), time.clone()).unwrap();
        time.advance(Duration::from_secs(1));
        assert!(clock.now().is_ok());
        // True time may now be past the leap, which the monotonic clock
        // doesn't count.
        time.advance(Duration::from_secs(2));
        assert_eq!(clock.now(), Err(ClockFault::Unsynchronized));
        assert_eq!(clock.status().fault, Some(ClockFault::Unsynchronized));
        // A sample taken after the leap reads again.
        clock.resync().unwrap();
        assert!(clock.now().is_ok());
    }
}
