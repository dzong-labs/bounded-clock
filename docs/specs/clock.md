---
title: The clock
type: specification
summary: "A clock reading brackets actual time between an earliest and a latest nanosecond; a wait resolves once the clock's earliest time has passed a given time."
status: evolving
---

# The clock

A clock never knows actual time, only a reading that brackets it. Times are `Nanos`, nanoseconds since the Unix epoch in a `u64`, which lasts until about the year 2554.

## The port

`Clock`, re-exported from the crate root, has two methods:

- `now()` returns a `Reading { earliest, latest }`, or a `ClockFault` when the clock can't be trusted. Actual time is at or past `earliest` and not past `latest`. `Reading::width()` is `latest − earliest`. On `LinuxClock`, `NtpClock` and `CrossCheckClock`, [`earliest` never steps back](#the-floor).
- `wait(until)` resolves once the clock's `earliest` time is past `until`, so actual time is certainly past it, or with the fault that stopped the wait.

A caller that orders events across machines stamps each with a reading's `latest` and waits on the stamp before it reports the event done:

1. Take `reading = now()`.
2. Stamp the event with `reading.latest`.
3. `wait(reading.latest)`.
4. Report the event done.

Actual time is not yet past the stamp when it is taken, and is past it once the wait resolves. An event that starts after another is reported done therefore takes a later stamp, from any clock whose reading contains actual time. `wait` reads the clock itself rather than sleeping a reading's width, so work done between steps 1 and 3 counts toward the wait.

Stamps need not be unique. Two events stamped with the same time overlapped.

## Faults

A clock refuses a reading rather than give one that may miss actual time. A caller that can't get a reading can't stamp until the clock recovers.

- `Jumped { by }`: the system clock moved more than 10 ms against the monotonic clock since the moment it is measured from, an `NtpClock`'s sample or a `LinuxClock`'s reference, as when a virtual machine is paused or moved, or a time service steps the clock. A sampling clock stays faulted until a fresh sample.
- `Drifted`: a new sample doesn't overlap the window, so the clock drifted faster than its allowance, and the window restarts from the new sample; or the window [measures](#the-window) the unslewed clock past the drift limit, and every reading and resync faults until it no longer does.
- `Unsynchronized`: the platform reports its clock unsynchronized, the Linux kernel's PLL is on, so chrony doesn't keep its clock, or the bound grew past 1 s, the most a wait should take, or the host was [suspended](#suspends) since the sample or the reference.
- `Regressed { by }`: the clock's reading ends short of an `earliest` it already gave, so one of the two misses actual time. `by` is how far the reading's own `earliest` is behind it. See [the floor](#the-floor).

## The floor

Left to itself, a reading's `earliest` steps back on a healthy host: the kernel adds 500 µs to `maxerror` once a second, a step of the system clock either way widens a reading, and a window drops its narrowest sample or raises its drift allowance. Each `LinuxClock`, `NtpClock` and `CrossCheckClock` therefore keeps a floor, the highest `earliest` it has given, and raises each reading's `earliest` to it. `latest` is left as it is. The floor is read and written under the lock the reading's clocks are read under: a reading whose clocks were read before the lock could be older than one already given, and fault a healthy clock.

A reading whose `latest` is short of the floor faults `Regressed`. The clock then stays faulted until a reading's own `earliest` reaches the floor: a `latest` past it isn't enough, since the floor may still be past actual time. A fault lasts about the size of the error that raised the floor, so a wrong reading an hour ahead faults the clock for an hour, or until it is restarted. A `Drifted` window restart keeps the floor, since either the old samples or the new one may be the wrong one.

`NtpClock` resets the floor when a sync clears a leap and agrees with the window moved back a second, since Unix time repeats that second. Such a sync may agree with the window as it is too, and is then certainly past the leap: a kernel that applied the leap itself stepped the system clock, so the older samples drop as jumped and leave nothing to disagree with. A leap that is kept, one cleared by a sync that agrees only with the window as it is, and a deleted leap leave the floor alone. A `CrossCheckClock` keeps one floor, over its clocks' raw readings, and theirs go unused. Its `NtpClock` counts its resets and each reading carries the count, so the cross-check resets with it, and never a floor raised by samples newer than the reading it compares.

The floor has a limitation. An `earliest` that was wrong, but short of every later `latest`, is given again until the clock's own `earliest` passes it, and nothing faults. A contradiction is caught only by a `now()` whose `latest` is short of the floor, since `status()` keeps no fault: if a resync moves the window behind the floor and `now()` isn't called until `latest` has passed it, that call returns `Ok` with `earliest` at the floor. So a reading rests on the clock's assumptions having held since it was built or last reset its floor, not only at the reading.

`DevClock` never steps back as it is, and `ManualClock` gives what it is set to.

## Time sources

A clock reads four clocks from a `TimeSource`: the system clock, which a time service may step or slew; a monotonic clock, which never steps but may be slewed with the system clock; an unslewed clock, which never steps and no time service adjusts; and an awake clock, which is the monotonic clock less the time suspended. The monotonic and unslewed clocks count a suspend only as well as the platform [puts it](#suspends). On Linux the monotonic clock must be slewed with the system clock, since `LinuxClock` compares the two over its whole life and carries as a step whatever one gains on the other. `OsTime` is the operating system's. On Linux its monotonic clock is `CLOCK_BOOTTIME`, which chrony slews along with `CLOCK_REALTIME`, by up to 83,333 ppm at its default, its awake clock is `CLOCK_MONOTONIC`, and its unslewed clock is `CLOCK_MONOTONIC_RAW` plus the time suspended, `CLOCK_BOOTTIME` less `CLOCK_MONOTONIC`. The unslewed clock is meant never to go back, but the OS clocks under it can where cores disagree: in a WSL2 VM on one development PC, reads of `CLOCK_MONOTONIC`, `CLOCK_BOOTTIME` and `CLOCK_MONOTONIC_RAW` ordered across CPUs each went back by about 9.1 µs. A moment that changes cores can then read as a suspend. The clock makes no allowance for it: this is taken for a fault of that PC, E59 in [assume-guarantee](../assume-guarantee.md), and the clock is sound where cores agree. Elsewhere all three are `Instant`, so no suspend is told, and one shows only as a jump, if at all. Cores can read `Instant` apart, 9.1 µs on one Windows PC, so `OsTime` gives the highest it has read. That stops it going back, not the disagreement: a sample taken on a core ahead and read on one behind ages short by up to that much, and a reading whose bound is narrower can miss actual time. Nor is there a limit to what it holds: if `Instant` fell by an hour, the clocks would stand still until it passed the highest again. An `NtpClock` would fault `Jumped` once the system clock had moved past the jump limit, and again after each resync. Until then, a sync made meanwhile measures no round trip, so its readings can miss actual time by about half of one. A source must say what its unslewed and awake clocks are: neither defaults to the monotonic one. `ManualTime`, behind the `test-util` feature, lets a test pass time on every clock, slew the system and monotonic clocks against the unslewed one, step the system clock alone, or suspend, adding a counted time to every clock but the awake one.

`moment()` reads the unslewed clock and then the system clock between two readings of the monotonic clock, and takes the monotonic time as their middle. The gap between the two is the moment's uncertainty. A composed unslewed value may fall short of the clock at its last read by no more than the time since its first, so it is short of the clock at the system clock's read by no more than the uncertainty. It tries up to three times for a gap of 1 ms or less, and keeps the narrowest. A thread descheduled between the reads widens the reading by that uncertainty instead of reporting a jump.

After a sample, actual time is read off the unslewed clock, so neither a step nor a slew of the system clock moves it. The system clock is compared with the monotonic clock, which a slew moves with it, for a step. For an `NtpClock`, a step of up to 10 ms, plus the uncertainty of the two moments it was measured between, widens the bound by its size. For a `LinuxClock`, which measures from its [reference moment](#the-linux-clock), the limit is 10 ms plus half of each moment's uncertainty, and the widening is the size plus those halves. A larger one is a jump. A pause the clocks miss shows only in that jump. A step or slew of the system clock back against actual time across the same span, by more than the drift allowance less what the monotonic clock counted beyond the unslewed one, hides the pause, and a reading can then miss actual time without a fault. This is a known limitation, A6 in [assume-guarantee](../assume-guarantee.md). An `NtpClock` also excuses from the jump check, on every platform, a divergence within twice the drift limit since the sample, though it still widens the bound. That is for a platform whose monotonic clock isn't slewed with the system clock.

### Suspends

On resume the kernel adds its estimate of the time slept to the system clock and to `CLOCK_BOOTTIME` alike, so the jump check sees nothing, and nothing bounds the estimate's error: an RTC read in whole seconds, or one that drifted, can put the sleep over a second wrong. So no sample or reference is read across a suspend.

The time suspended, the monotonic clock less the awake one, changes only at a resume. A moment reads the awake clock before and after each of its monotonic reads, so it has a value the time suspended was no more than before its system clock read, and one it was no less than after. Two moments differ for certain where one's lower value is past the other's upper one. A thread preempted between the reads only moves the two apart, so where cores agree on the clocks this never happens without a suspend. With the reads run together they are tens of nanoseconds apart. A moment with them more than 1 ms apart is retried, as one with its monotonic reads apart is.

- `NtpClock` faults `Unsynchronized` until a sync after the suspend, which drops the older samples without faulting `Drifted`. An exchange that a suspend fell within gives no sample. The next sync comes as scheduled, so a resync is at most 64 s after the resume.
- `LinuxClock` carries more than 1 s from the moment that tells the suspend and becomes the reference, so it faults `Unsynchronized` until [chrony has measured](#the-linux-clock) after it. chrony drops its samples itself when the system clock jumped by 10 s or more. After a shorter sleep it keeps them, and the fault lasts until every source's regression has passed the suspend, as after a step `makestep` made. `refresh` tells a suspend as a reading does, so one is dated within a refresh interval on a clock nothing reads. `ClockStatus.carried` counts it as more than 1 s.
- `CrossCheckClock` serves the side that reads again first, unchecked, and faults while both do.

Three things aren't told, and readings can then miss actual time without a fault: a sleep the kernel adds nothing for, E56 in [assume-guarantee](../assume-guarantee.md); a suspend before a `LinuxClock` was built, E57; and a sleep that adds less than the time a preempted moment's reads are held apart, though the next reading of a `LinuxClock` still tells it.

## NTP

An NTP exchange records four times:

- T1: the client sends the request, by the client's clock.
- T2: the server receives it, by the server's clock.
- T3: the server sends the reply, by the server's clock.
- T4: the client receives the reply, by the client's clock.

From them:

- Offset = ((T2 − T1) + (T3 − T4)) / 2, how far the client's clock is behind the server's. It assumes the request and the reply took equal time.
- Round trip = (T4 − T1) − (T3 − T2), the time spent on the network.
- Bound = round trip / 2 + root delay / 2 + root dispersion + the server's precision. The first three are RFC 5905's root distance; the precision, 2^precision s, is the server's term in the peer dispersion of RFC 5905 §8, since its clock reads only that finely. §8's other terms are the client's: its frequency tolerance over the exchange, which the drift allowance covers from T1, and its own precision, which Linux's nanosecond clock reads keep below the 1 ns the bound already rounds to. The server read its clock at some point during the round trip, so the offset is off by at most half the round trip. The root delay and root dispersion are the server's own uncertainty about actual time. The round trip's half, the root distance and the precision each round up to whole nanoseconds, and 1 ns more covers the fractions of a nanosecond the server's timestamps lose in conversion, so rounding never narrows the bound.

An exchange gives the range offset ± bound.

### Servers

The server list is injected into the synchronizer; the clock holds no list of its own. A deployment gives at least four servers from independent operators. A sync needs three answers, and the fourth keeps the sync going while one is unreachable. Servers that smear leap seconds, such as Google's and AWS's public servers, disagree with the rest near a leap second and aren't mixed with them.

Servers that offer NTS include `time.cloudflare.com`, `nts.netnod.se`, `ptbtime1.ptb.de` and `nts.time.nl`.

### A sync

A sync asks every server at once, and gives each query 1 s, after any NTS key exchange. Of `n` answers, up to `f = (n − 1) / 2` may be falsetickers, the most a majority can outvote, and the clock keeps the interval from the lowest to the highest point that at least `n − f` answers cover. It finds them with the two scans of RFC 5905 §11.2.1, steps 3 and 4, as Marzullo's algorithm does. A server whose range holds no point a majority covers is a falseticker, even inside the interval, which can span a gap between two majorities. RFC 5905 starts from `f = 0` and assumes another falseticker only when no interval is found: that gives the tightest interval it can justify, but believes a lying server whose range still overlaps the rest. The clock holds `f` at the most a majority can outvote instead. The bound is wider when servers only partly overlap, but it contains actual time whenever the honest servers are a majority, which is what a reading promises. A sync needs answers from at least three servers, so they can outvote one wrong one; with fewer it fails with `TooFewAnswers`, and the window stays as it was. When no point is covered by a majority, the sync fails with `Disagree`.

An answer is measured against the moment its request went out. T4 is that moment's system clock plus the unslewed time to a moment taken on receipt, plus that moment's uncertainty, so a step of the system clock during the exchange doesn't skew the round trip, and T4 is never early. Each answer then moves to the moment the sync stores its sample: actual time follows the unslewed clock, so a step of the system clock in between moves the offset, not actual time, and the bound grows by the drift limit over the unslewed time between, as [the window](#the-window) says.

The offset is measured against the line the request moment draws, its system clock at its unslewed value and advancing with the unslewed clock. The unslewed clock is read before the system clock, so the request leaves at or past the line's system time: T1 can only be early, as T4 can only be late. Either lengthens the round trip, moving the offset by half the error and widening the bound by as much, so the interval grows on one side and still contains actual time. The stored moment's uncertainty needs no term: reading the sample takes that moment's system and unslewed clocks out again, leaving the request's line, the offset and the unslewed time since. The uncertainty of the moment a reading is taken at, which its unslewed value may be short by, widens the reading through the jump check.

A leap second any agreeing server announces is noted in the sync's report, which lists each kind announced. A false leap costs reads from the end of the month until the next sync, and longer while syncs fail; a missed one leaves readings a second off, so one honest server is enough. The leap indicator warns of a leap "in the last minute of the current month" (RFC 5905 §7.3), and "it is RECOMMENDED that NTP servers wait until the last day of the month before broadcasting leap seconds" (RFC 8633 §3.7). An announcement therefore counts only when the sample's `earliest` falls on that day, and never for a leap the sample is already past. The same section asks that clients poll at least every 24 hours so the notice isn't missed; the refresher syncs every 64 seconds, and a day of failed syncs is an alert in its own right. The window reads actual time off the unslewed clock, which a leap second doesn't repeat or skip as Unix time does, so once a leap is noted, a reading whose `latest` reaches the month's last second faults `Unsynchronized`, whatever the leap's kind. Unix time repeats that second after an inserted leap, so a reading from its first pass could otherwise come out again after the leap, earlier than one already given. The leap is cleared by a sync certainly past it, or by one that agrees with the window only once its samples are moved by the second the leap moves Unix time: back for an inserted second, which Unix time repeats, forward for a deleted one. Such a sync replaces the window, whether the system clock stepped or slewed through the leap. A sync that agrees with neither faults `Drifted`. One that agrees both ways replaces the window, and keeps the leap unless it is certainly past it, since it can't otherwise tell which side of the leap it fell on. A sync certainly past a leap that agrees with the window only as it is keeps the window, since Unix time didn't move. A leap once cleared isn't noted again, though servers still announce it. A sync announcing the other kind for the same month joins the leap pending, so later syncs can't flip its direction. When agreeing servers announce both kinds, the clock clears the leap only once a sync is certainly past the month's end, and takes a sync that agrees with the window moved either way as past it, so a server announcing the wrong kind can't hide the real one.

Server names are resolved on every sync, so a pool's addresses can change. A lookup runs on a thread of its own, since a system lookup can't be interrupted. A query that finds a lookup of its name still running waits on it, within its own deadline, rather than starting another. A lookup running longer than a poll is taken to be stuck, and the next query starts a fresh one beside it, up to three threads a name in each server list, so one stuck lookup doesn't silence a server and a resolver that hangs can't hold more than three threads a name in a list. A lookup whose resolver panics, or that the system can't start a thread for, fails that query alone, and any query waiting on it, each with its own reason. Every address a name resolves to is tried in turn, each with an equal share of the time left, so a dead address doesn't starve a working one. Each gets a request of its own, with its own send time and, over NTS, its own cookie and identifier. A datagram that isn't a server's reply to the request, such as a stray or forged one, is skipped rather than ending the query. Resolving, connecting, sending and receiving all count against a query's 1 s.

A server that answers Kiss-o'-Death is asked less often, as it requests. A kiss over NTS is honored as written. A kiss over plain NTP isn't authenticated, and an attacker on the path can forge one, so it is honored within limits:

- It holds a server for at most 1024 s, `DENY` and `RSTR` included.
- A raised poll halves back toward 64 s with each answer.
- When fewer than three servers are askable, the sync asks held servers anyway, those whose holds end soonest, and reports them as overridden.

### The window

The clock keeps a window of the last eight samples. A sample's bound grows by the drift allowance from the moment it was taken, so an old sample stays valid but loosens.

The drift limit is 500 ppm of actual time: over any span, the unslewed clock counts within 500 ppm of the actual time that passed. A bound grows over unslewed time, which may count that much slow, so 1 s of unslewed time can stand for 1 s / (1 − 500 ppm) of actual time, and the limit per unit of unslewed time is 500 ppm / (1 − 500 ppm): 500.251 ppm, rounded up. Growing at 500 ppm of unslewed time would fall short by 0.25 ppm, 16 µs over a 64 s poll. The clock intersects the window, so one exchange with a slow round trip doesn't widen the bound. A sample that doesn't overlap the window is a `Drifted` fault, and restarts the window.

The allowance is measured from the window. Each sample gives actual time less the unslewed clock, `e = wall + offset − unslewed`, so any two samples bound the unslewed clock's rate against actual time, per unit of unslewed time, to `((eⱼ − eᵢ) ± (bᵢ + bⱼ + uᵢ + uⱼ)) / (unslewedⱼ − unslewedᵢ)`, where `b` is a sample's bound and `u` its moment's uncertainty, rounded outward. The rate lies where every pair's range meets. The allowance is the larger end of that range plus half, plus 20 ppm, capped at the drift limit. Neither the system clock's rate nor a slew enters: `wall + offset` is actual time whatever the system clock does, and no time service adjusts the unslewed clock. The measure is of the oscillator as the kernel calibrated it, which chrony's correction of the frequency doesn't reach, so the allowance holds the oscillator's whole error and a reading is wider by it than on a clock chrony disciplines.

A range that lies wholly outside the drift limit proves A5, or a sample's bound, broken. Actual time less unslewed time, per unit of unslewed time, stays within −499.750 and +500.250 ppm under A5, so a range faults when its low end is past 500,250 ppb or its high end below −499,750 ppb: the range is rounded outward and the limits inward, so no clock within A5 faults this way. A range that touches a limit doesn't fault. `now()` and `resync()` then fault `Drifted`, so a refresher's report shows it, and `status()` keeps showing the measured range. The window isn't restarted while it measures past the limit, even by a sample that doesn't overlap it: the fresh sample alone would be unmeasured, and read actual time wrongly again. It takes new samples as usual, and the clock reads again once they and the older ones no longer measure past the limit, by leaving no rate in common or by the older ones leaving the window. The first samples after a sync or a restart, a range too wide to exclude the limit and pairs that don't meet show nothing. So a host past the limit can escape the fault, and its readings can miss actual time until the next sync, or longer where [the floor](#the-floor) carries a wrong `earliest`: when its rate varies so much that the pairs don't meet, as at 800 then 900 ppm with 1 ms bounds and 64 s between samples, which restarts the window; and when a step of its system clock past the jump limit, or a leap that restarts the window, drops the older samples.

The measure assumes the rate holds steady across the window, about eight minutes, and wanders within the floor during a read, A11 in [assume-guarantee](../assume-guarantee.md). The margin and floor cover the slow change that temperature brings, and a sudden change shows as a `Drifted` sample, which restarts the window unless the window measures past the limit. The measured allowance holds only over the window's baseline, from its oldest sample to its newest. Past the baseline, as in a sync outage, the bound grows at the drift limit. With fewer than two samples, or pairs whose ranges don't meet, the allowance is the drift limit. The jump check excuses, on every platform, a divergence of the system clock from the monotonic clock of 500 ppm of monotonic time, each way, twice over, whatever the allowance.

`now()` returns actual time where the window's samples meet. It never touches the network. The system clock itself is never set.

### Resync

`resync()` takes a new sample into the window. When the servers can't be reached, the window stays as it was and its bounds keep growing. A refresher calls it every 64 seconds, NTP's shortest standard poll, and passes each result to a report callback; it asks the clock's `refresh_interval` after each refresh, which on a `LinuxClock` holding a step is a second, and times the next from the refresh's end, so a period is the interval and the time the refresh took; a server held by Kiss-o'-Death sits out on its own schedule. At that rate drift adds about 32 ms between syncs at the drift limit, and a few milliseconds at a measured allowance.

### NTS

Network Time Security, RFC 8915, authenticates NTP. A TLS 1.3 handshake on TCP port 4460 agrees keys and hands the client cookies. Each query, still over UDP port 123, then carries a cookie and an authentication tag, and a forged or altered reply is dropped. NTS doesn't prevent delay, but a delayed reply has a longer round trip, which the bound already counts. NTS replaces the transport; the offset, bound, sync and window stay as they are.

A key exchange finishes within 5 s in all, counting resolving and connecting, and every socket read and write; its response is refused past 64 KiB. The client keeps at most eight cookies, and refuses one whose field passes 1,024 bytes, so a request carrying a cookie and seven placeholders fits the 9,216-byte datagram macOS sends by default. A failure of the protocol is a `ClockError::Nts` whose `NtsError` names it: a response too long, a refusal with the server's error code, an unknown critical record, no agreement on NTPv4 with AES-SIV, no cookies, cookies too large for a request to carry, an invalid host name, checked before any lookup, or an invalid trusted certificate, a TLS error, including one the handshake raises, no cookie left, no randomness from the system, a request that couldn't be sealed, or an `NTSN` NAK. A query whose thread panics fails for its server alone, as `ClockError::Panicked`. A reply that doesn't verify is skipped, and the client waits for one that does until the query times out. A reply is read whole, up to the largest datagram, however large the server's cookies. A server forgets its cookies with an `NTSN` Kiss-o'-Death, which comes unauthenticated: the client honors it only when it echoes the request's unique identifier, and then repeats the key exchange.

`Servers::nts` names NTS servers, checked against Mozilla's roots or, with `trusting_only`, a private root, and fails if TLS 1.3 can't be set up; `Servers::new` names plain NTP servers. Each server keeps its own roots, resolver and deadline, so lists joined with `and` keep theirs. A list can mix both, but a production list is all NTS. `Servers::answering_within`, behind `test-util`, sets the deadline of each query to the servers listed so far, 1 s by default: resolving, sending and the reply all count against it. A test whose servers answer on a loaded machine waits longer, so a slow reply doesn't fail the sync.

## Clocks

`SystemClock`, `LinuxClock`, `CrossCheckClock` and `NtpClock` are built by `prime`, which takes the first read a clock needs before it can give a reading, and fails if it can't; it returns the clock, not a reading. The last three also have `prime_with`, which takes the time source.

- `SystemClock` is the production clock. `SystemClock::prime(Mode::CrossCheck(servers))` builds a [cross-checked clock](#the-cross-checked-clock). `SystemClock::prime(Mode::Chrony { fallback })` takes the Linux kernel's clock when chrony answers on its command port and the kernel reports a bound. Otherwise it syncs an `NtpClock` from `fallback` when that is `Some(servers)`, and returns the error when it is `None`: `ClockError::Chrony` when chrony can't be reached, which a caller must not retry as it would a fault, or `ClockError::Fault(Unsynchronized)` while the kernel isn't synchronized. Off Linux, `fallback: None` fails with `ClockError::NotLinux`. The operator chooses the mode, since opening the network to NTP servers is a decision about the host's exposure. `SystemClock` is an enum, not a trait object, because `wait` returns `impl Future`.
- `LinuxClock` reads the kernel's `maxerror` through `adjtimex`, and chrony's reports over its command port; see [The Linux clock](#the-linux-clock).
- `CrossCheckClock`, on Linux, reads a `LinuxClock` and an `NtpClock` at each reading; see [The cross-checked clock](#the-cross-checked-clock).
- `NtpClock` asks the servers directly, and is the only clock on Windows.
- `DevClock` is a counter with `earliest` equal to `latest`, for a single process. Each reading is one nanosecond past the last, and its waits never sleep.
- `ManualClock`, behind the `test-util` feature, is set by hand to a reading or a fault. A test can hold a wait and then release it.

### The Linux clock

chrony keeps the kernel's `maxerror` current, and the kernel grows it by 500 ppm between updates. An unsynchronized kernel faults `Unsynchronized`, since the kernel stops growing `maxerror` at 16 s. chrony clears the kernel's `STA_UNSYNC` on Linux only when its configuration has `rtcsync`, so without it `SystemClock` never takes the Linux clock: it takes NTP where `fallback` allows, and otherwise `prime` fails `Unsynchronized`. chrony turns the kernel's PLL off when it starts, and systemd-timesyncd, and ntpd unless its kernel discipline is off, turn it on when they slew, so a kernel with `STA_PLL` set isn't chrony's and faults `Unsynchronized` too.

The kernel's bound doesn't cover a step it wasn't told of, so each reading compares the system clock with the monotonic clock since a reference moment, at first the sharpest of eight taken when the clock is built. It reads the kernel and both clocks under one lock, so readings are stored in order. A time service slews the two clocks together, so only a step moves one against the other. Each moment reads the system clock within half its uncertainty of the middle, so a divergence `m` between moments of uncertainty `u_r` and `u_n` is a move of at most `|m| + u_r/2 + u_n/2`, each half rounded up.

- Where `|m|` is past `u_r/2 + u_n/2`, it is a step. All it can be, `|m| + u_r/2 + u_n/2`, is added to the carry, and the new moment becomes the reference.
- Otherwise nothing is carried. The reading's bound widens by `|m| + u_r/2 + u_n/2`, and the reference stays.
- A new moment sharper than the reference, `u_r > 2 u_n + 10 µs`, replaces it, and `|m| + u_r/2 + u_n/2` is carried.

The kernel is read before the system clock, and a process paused between the two can come back to a system clock chrony has since slewed past the `maxerror` it read. So each reading also reads the monotonic clock before the kernel, and widens by an eighth, rounded up, of the monotonic time from then to the latest its moment can have read the system clock: more than the kernel can slew, whatever chrony writes meanwhile. Unpaused it is well under a microsecond; a pause of about 8 s faults that reading `Unsynchronized`.

The carry stays whole in the bound of every later reading until chrony has measured after it, as A12 in [assume-guarantee](../assume-guarantee.md) states. A release leaves the reference as it is. chrony doesn't detect a step it didn't make that is under 10 s, and rewrites `maxerror` from its own estimate on packets before it has measured the step, so a drop of the kernel's bound is no sign that it has.

The clock asks chrony instead. `LinuxClock::refresh`, which the refresher calls through `SystemClock::refresh` every 64 s, and every second while a step is carried and chrony answers, reads chrony's `tracking` report, and while a step is carried its `sources` and `sourcestats` reports too. `refresh_interval` gives that schedule to a caller that refreshes on its own. Before it asks chrony, `refresh` compares the system clock with the monotonic clock as a reading does, so a step or suspend no reading has seen is carried from then, and chrony's samples since count towards releasing it. A jump it sees is still the next reading's to report, and of several, the first. A `CrossCheckClock` skips the comparison when a reading under way holds the clock for 500 ms, since the reading compares them itself. The carry is released when two reads agree that chrony has measured after the latest step:

1. chrony selects a source, and every source that has samples, whether or not chrony can reach it or would select it, has its oldest sample after the step: the age of its latest sample plus its regression's span is short of the step's age on the monotonic clock by more than 2 s and the step carried, rounded up to a second. chrony gives both in whole seconds, and dates a sample taken before a step back by the stepped clock, so the sample looks younger by the step. The read notes `tracking`'s `Last offset`, `RMS offset` and `Update interval`, which chrony sets only at a reference update, and these sources. The sources chrony marks combined aren't enough: chrony reselects without an update, after another source's sample or when one turns unreachable, so the sources it marks show its latest selection, not what its latest update combined. Nor are those it can reach. `Ref time` can't mark an update: chrony fuzzes it by up to a second, and moves it at any change of frequency or offset, measured or not.
2. A later read finds the same of every source that then has samples, each of them among those noted, and those three fields changed: chrony has made a reference update since, resting only on samples taken after the step. Each read in between must find the same, its sources among those noted, and must end within 2 s of the start of the read before it, so that no source chrony combined at the update was reset in between: chrony replaces an NTP source's address only after eight polls without an answer. A read that fails, or comes later, starts the watch again. A refresher reads a second after its last read ends, so two reads together must take under about 1 s, or the watch never completes.

A source that answered before a step and then went offline therefore holds the carry until it answers with new samples or is removed, and once the carry and the kernel's bound pass 1 s, readings fault `Unsynchronized` for that time. A `noselect` source with old samples is waited for too, though chrony never combines it, since its report doesn't say it is one. A source that has never had a sample isn't waited for.

chrony makes one sample of a `refclock`, or of a source with the `filter` option, from several measurements, and can date it after a step though some came before. The clock can't tell, so it can release the carry too early ([#80](https://github.com/dzong-labs/bounded-clock/issues/80)).

The clock reads no samples after a release, so it relies on chrony taking in each measurement within 4 s of making it, and a release comes at least 4 s after the step. A source with no samples at the release can break this with `xleave`, `peer` or a `maxdelay` above 4 s, and any source can when a restarted chrony reloads an old dump ([#82](https://github.com/dzong-labs/bounded-clock/issues/82)).

A step neither a reading nor a refresh sees can't be carried. Where chrony measures such a step, and a later step undoes it before one sees it, readings can miss actual time by up to that step, without a fault: E53 in [assume-guarantee](../assume-guarantee.md). Reading often narrows the window, and the refresher bounds it to its period.

A new step restarts the watch, and adds to what's carried, so steps that come faster than chrony can measure after them, such as a guest agent's every minute, add up. Once the carry and the kernel's bound pass 1 s, readings fault `Unsynchronized` until chrony has measured after the latest step. Releasing the carry at the first measurement after a step isn't enough: chrony combines sources that haven't sampled since, and its regressions keep samples from before the step, so its first estimates take in only part of it. Without the refresher, or a caller that refreshes as `refresh_interval` says, a carried step is never released, and every later reading stays wider by it.

A step chrony makes itself, as `makestep` does, is carried too: the clock can't tell it from another's. chrony corrects its samples on its own step instead of dropping them, so its sources keep samples from before the step, and the carry lasts until each one's regression has passed it, at chrony's longest polls for hours. A step of 1 s or more faults readings `Unsynchronized` for that time. An operator limits `makestep` to startup, as `makestep 1 3` does, before a service reads the clock.

chrony answers these reports on UDP port 323 at `127.0.0.1` and `[::1]`, to any local process: chrony allows its command port from localhost whatever `cmdallow` says, and its default `opencommands`, from chrony 4.7, include `tracking`, `sources` and `sourcestats`. The client speaks version 6 of chrony's command protocol, whose four reports have kept one layout since chrony 3.0, and each request waits 100 ms for its reply. A reply that refuses, is malformed, answers another request or doesn't come counts as chrony unreachable, never as a report. chrony shifts its sources down when it drops one, so a report reads the update, the count and each source's address again after its walk, and a change counts as unreachable too. One refresh reads chrony at a time, so an older report never settles after a newer one. A container in its own network namespace doesn't reach the host's chrony. `LinuxClock::prime` fails with `ClockError::Chrony` when chrony doesn't answer. Unreachable later, as while chrony restarts, the clock keeps any carry whole, readings go on, `refresh` returns the error, and `ClockStatus` reports how long chrony has been unreachable and the step carried. The kernel's bound alone stays sound while it grows, so no reading faults for it, unless ntpd or systemd-timesyncd takes over the clock and turns the PLL on.

A process that starts after a step chrony hasn't yet measured has no earlier moment to compare with, and can't know of the step: E41 in [assume-guarantee](../assume-guarantee.md) is this known limitation.

### The cross-checked clock

`CrossCheckClock` is a `LinuxClock`, its primary, checked at every reading against an `NtpClock`, its reference. Both are read at one moment, so time passing between the two reads can't separate them, and neither applies its own floor. The kernel is read just before that moment, and `refresh` doesn't wait for a reading, so it can release a carried step in between. The reading then has a `maxerror` and a system clock that may be from before chrony's update, so it keeps what was released since the kernel was read, adding any step it sees itself, and so does `status()`.

- Where both read and their readings overlap, the narrower is served, the kernel's when they are as wide. Readings that share one nanosecond overlap.
- Where they don't overlap, one of them is wrong. The kernel side raises what it carries, as a step, to the distance from the system clock to the far edge of NTP's reading, plus the `maxerror` it read, what the system clock may have slewed since, and the moment's uncertainty, and NTP's is served. The step left in the system clock is no more than that, since the rest of the error is within those three, so its reading holds actual time whatever `maxerror` chrony writes, and however it slews out an earlier correction, before it has measured the step. A later step adds to the carry. Only [chrony's reports](#the-linux-clock) release it: NTP agreeing again doesn't. A kernel side released while the two are still apart is widened again at the next reading.
- Where one faults, the other's reading is served, unchecked, and [`ClockStatus`](#status) says which faulted. A carry that takes the kernel's bound past 1 s faults the kernel side until it is released, so NTP's reading, where it has one, is served alone.
- A step of the system clock past the jump limit and what `NtpClock` [excuses](#time-sources) faults the first reading that sees it `Jumped`, and then `NtpClock` until its next sync, up to 64 s while syncs succeed, so the check is off for that time. A step of about 1 s or more takes the kernel's bound past 1 s as well, so the whole clock faults until that sync.
- Where both fault, the clock faults with the kernel side's fault.

The clock's one [floor](#the-floor) is over what it serves, so `earliest` never steps back when it switches, and a served reading that ends short of the floor faults `Regressed`, even where the other clock's reading would not.

`refresh` reads chrony, and syncs NTP when 64 s have passed since the last sync began, so the servers are never asked sooner, however often chrony is read. A sync can take seconds, so while one runs and a step is held, chrony is read each second beside it and once as it ends, which the release needs. `refresh_interval` is the kernel side's, or the time until the next sync is due when that is shorter, so a step released between syncs doesn't put the next one off. `refresh` returns the sync's error, or else chrony's last. The clock's fault counts are of its own readings and its syncs' faults.

`CrossCheckClock::prime` fails as `LinuxClock::prime` does when chrony doesn't answer or the kernel isn't synchronized, and `SystemClock` then takes `NtpClock` from the same servers, unchecked for the life of the process, as it does off Linux. It fails when the first sync fails. NTP lost later shows in `ClockStatus` as `failed_syncs` and a growing `since_sample`, while the kernel reading is checked against a bound that grows.

A step that leaves the kernel's reading overlapping NTP's is unseen ([E50](../assume-guarantee.md)).

Around a leap second `NtpClock` faults `Unsynchronized` on purpose, from the month's last second until a sync past the leap, so the kernel's reading is served alone and unchecked, and `LinuxClock` doesn't handle leaps ([E52](../assume-guarantee.md), [#71](https://github.com/dzong-labs/bounded-clock/issues/71)).

## Status

`status()` on `NtpClock`, `LinuxClock`, `CrossCheckClock` and `SystemClock` gives a `ClockStatus` for metrics: the reading's width, the current fault if any, counts of each fault kind since start, the time since the newest sample, the failed syncs, the last sync's report, for `NtpClock` the measured drift range, the allowance and its baseline, and for `LinuxClock` the step carried and how long chrony has been unreachable, and for `CrossCheckClock` both. A `CrossCheckClock` also says in `unchecked` when the reading is served from one side because the other faulted: `Unchecked::Kernel` or `Unchecked::Ntp`, naming the side that faulted and carrying its fault. It is `None` while both read, when no reading is served, where `fault` says why, and on the other clocks, a `SystemClock` that took NTP alone among them. It comes from the same samples as the width and fault. It doesn't take a reading, so it never counts a fault, moves `LinuxClock`'s jump check, or raises or latches [the floor](#the-floor): its width and fault are what `now()` would give, except that `LinuxClock`'s never reports a `Jumped`, which the next reading would. Exporting it, and alerting on it, belong to the service that runs the clock. The refresher's report callback carries each refresh's result.

## Deployment

Production runs on Linux 3.2 or later, the oldest kernel Rust's standard library supports. Each of these has `CLOCK_BOOTTIME`, added in 2.6.39, and `CLOCK_MONOTONIC_RAW`, added in 2.6.28. Other platforms are for development, where `SystemClock` is an `NtpClock`.

The Linux clock needs chrony keeping the kernel's clock with `rtcsync`, its command port reachable at localhost, and the refresher running, or `refresh` called as `refresh_interval` says, so that carried steps are released. `makestep` limited to startup, as `makestep 1 3`, keeps chrony's own steps from holding a carry for hours. On a host whose kernel doesn't report a synchronized clock or has its PLL on, or where chrony can't be reached, as on ECS on Fargate, `SystemClock` takes `NtpClock` when `fallback` names servers, and fails at construction when it doesn't.

`Mode::CrossCheck` needs both of these: chrony as the Linux clock does, and the servers below.

- The host reaches at least three servers from independent operators: outbound UDP 123 for queries and TCP 4460 for NTS key exchange.
- Internet servers give bounds of tens of milliseconds, and the bound grows by up to 32 ms between syncs until the window has measured its drift, so a wait on a fresh reading's `latest` takes tens of milliseconds.
- Amazon Time Sync at `169.254.169.123` smears leap seconds, so it isn't mixed with the servers above.

## Required tests

A clock whose reading misses actual time reverses the order of stamps without an error. Its tests therefore cover a clock that is wrong, stepped, paused or lied to, as well as one in good order. Each class below is required.

1. **Readings.** Every reading has `earliest` at or before `latest`, contains actual time, and saturates rather than wraps at both ends of `u64`. A bound past 1 s faults.
2. **Waits.** `wait` resolves only once `earliest` is past `until`, takes another sleep when the bound grows during one, returns at once when `until` is already past, and ends with a fault the clock reports.
3. **Real-time order.** Across simulated nodes whose clocks err anywhere within their bounds, an event that starts after another is done gets a later stamp.
4. **Steps and pauses.** A step within the allowance widens the reading, a larger one faults, a suspend faults until it is measured, and a thread descheduled between clock reads widens the reading rather than faulting.
5. **Drift and the window.** A sample's bound grows by the allowance over the time since it was taken, measured from the window within its baseline and the drift limit past it, or the drift limit when the window can't measure. A rate that wanders within the floor keeps actual time in every reading; a sudden change gives `Drifted`. The window reads where its samples meet, holds eight, and restarts on a sample that disagrees. A failed resync keeps the window.
6. **Faults.** Each fault is reported where [Faults](#faults) says, and counted by kind.
7. **NTP arithmetic.** Timestamps convert between NTP and Unix time to the nanosecond in both eras, and offset, round trip and root distance follow [NTP](#ntp).
8. **NTP replies.** Each refusal: an unsynchronized server, a precision coarser than 2^−6 s (15.6 ms, the coarsest common tick), and an offset out of range. A datagram of the wrong length, not in server mode, or answering another request is passed over, unless NTS authenticated it, when it is refused. A server's clock that runs backwards gives no negative round trip.
9. **Agreement.** The interval a majority covers is kept, a liar whose range overlaps the rest widens it rather than moves it, falsetickers up to the tolerance are dropped, and more fail the sync, as do fewer than three answers.
10. **The synchronizer.** Parallel queries, Kiss-o'-Death, re-resolution, the leap indicator, and the refresher's interval and backoff.
11. **NTS.** Key exchange, cookies, and refusal of a forged or altered reply.
12. **Platform bounds.** Linux's bound is the kernel's `maxerror`, an unsynchronized kernel faults, and a step is carried until chrony has measured after it.
13. **The cross-check.** A disagreement widens the kernel side over NTP's reading, whatever kernel bound follows, and is released only as a step is; the narrower reading is served; one fault leaves the other clock and two fault; the floor holds across switches; NTP syncs no oftener than every 64 s.
14. **Choosing the clock.** `SystemClock` takes the Linux kernel's clock when chrony answers and the kernel reports a bound, NTP otherwise when the mode allows it, and fails when it doesn't. `refresh` takes a new sample for a clock that samples, and asks chrony for the Linux clock.
15. **Test clocks.** `DevClock` counts one past its last reading, never waits, and starts after a given time. `ManualClock` holds a wait until it is set past `until`, and a fault ends it.
16. **Platforms.** A workflow, run weekly and by hand, runs the clocks against real time services: `LinuxClock` under chrony, and NTS from the public servers, both on Linux.
17. **Fuzzing.** `cargo-fuzz` targets, and a property test in CI, assert the NTP reply parser, the NTS parsers and chrony's reply decoder never panic on arbitrary input.
18. **Mutation testing.** `cargo mutants` leaves no surviving mutant in the clock arithmetic.

Classes 3 and 4 drive the clocks through `ManualTime`.

Tests are deterministic: a test reads none of the machine's clocks, never sleeps and doesn't depend on timing, but drives the clocks through `ManualTime` or scripted reads. The platform tests, which check a real host and public servers, are apart. These don't yet keep the rule:

- Query, key-exchange and lookup deadlines run on the OS's clocks, so every test over a socket or a lookup reaches them, some wait one out, and some bound their own waits in real time.
- `SystemClock`'s constructors take no time source, so their tests read the OS's clocks.
- Some `LinuxClock` and cross-check tests read the OS's clocks or wait in real time.
- One `ManualTime` test races two threads, the property tests are unseeded, and TLS checks certificates against the system clock.

### Cases

The cases each class covers, at minimum.

#### Readings

1. A property test over samples, moments and elapsed times asserts `earliest <= latest`, and that a modeled actual time within the sample's bound plus drift lies between them.
2. A reading near zero saturates `earliest` at 0, and one near `u64::MAX` saturates `latest` at `u64::MAX`.
3. A bound of exactly 1 s gives a reading, and one past it faults `Unsynchronized`.
4. `earliest` holds when a raw reading's steps back, for each cause [the floor](#the-floor) names.
5. A reading short of the floor faults `Regressed`, stays faulted until its own `earliest` reaches the floor, and a `status()` changes none of that.
6. A sync that clears a leap and agrees with the window moved back resets the floor, and no other sync does.
7. A reading holds the floor's lock while its clocks are read.

#### Waits

1. `wait` until a time equal to `earliest` sleeps at least 1 ns.
2. `wait` until a time already passed resolves without sleeping.
3. With a test clock whose bound grows during a sleep, `wait` sleeps again and resolves only once `earliest` is past `until`.
4. After `wait(reading.latest)` resolves, `now().earliest` is past it, for each clock.
5. A fault set while a wait sleeps ends the wait with that fault.

#### Real-time order

1. A simulation runs several nodes, each with a clock offset anywhere within its bound and drifting at up to 500 ppm of actual time, and random histories of overlapping and sequential events. For every pair where one event starts after the other is done, the later event's stamp is greater.
2. The same simulation with one clock outside its bound finds a reversed pair.
3. The simulation runs on paused time with a fixed seed, and a failure prints the seed.

#### Steps and pauses

1. An `NtpClock` on `ManualTime`, stepped 5 ms forward or back, reads actual time with its bound widened by 5 ms.
2. Stepped 20 ms, it faults `Jumped` with the step's size and sign, and reads again after a fresh sample.
3. A `LinuxClock` on `ManualTime` faults on a 20 ms step, and reads again at the next moment. A property test steps it between moments of any uncertainty, with releases, and every reading that doesn't fault contains actual time. A step within the moments' uncertainty, or measured short by it, stays covered at every later reading, a clock is built on the sharpest of several moments, and a reference is replaced only by a clearly sharper moment.
4. A suspend of any length, as little as 1 µs, that the kernel counts short faults each clock `Unsynchronized`, wherever in a reading, a moment or an exchange it falls, until a sync or chrony's measurement after it, and the reading then contains actual time. chrony's samples from before it don't release the fault. A moment preempted between any two reads doesn't fault.
5. A moment whose monotonic reads are far apart is retried up to three times, keeps the narrowest, and excuses that much step.
6. A system clock before the Unix epoch reads as 0 without a panic.
7. A step of the system clock during a sync, between a request and its reply or between a reply and the sample, leaves the reading containing actual time.
8. An answer moves to a later moment by the unslewed time between, less the system clock's movement, and saturates past an `i64`.
9. Slews of 9,375 to 83,333 ppm either way, over 1 to 11 s, leave an `NtpClock`'s reading containing actual time, before and after a resync, and leave the measured drift and the sample's age alone.
10. A property test slews the system and monotonic clocks by up to 101,000 ppm against an unslewed clock within A5, and every reading that doesn't fault contains actual time.
11. A step back within the drift allowance over a pause the clocks miss, after the unslewed clock has used the allowance up, misses actual time, as A6 says.
12. On Linux, `OsTime` asks each method's own clock, and its unslewed clock reads `CLOCK_MONOTONIC_RAW` plus the longest time suspended seen, so a read held up between the others doesn't take it back. Elsewhere, an `Instant` that steps back leaves each clock at its highest, and tells no suspend. CI runs only on Linux, so it tests the clamp itself, and a run off Linux tests that `OsTime` uses it.
13. A reply received while the composed unslewed read comes out short isn't stamped before it came.
14. A source whose monotonic, unslewed or awake clock goes back, alone or together, within a moment, after a sample, after a reading, during a sync or between syncs, never moves `earliest` back, and never leaves a reading further from actual time than it went back.

#### Drift and the window

1. An unmeasured sample's bound after 2 s of unslewed time has grown by 1,000,502 ns, the drift limit rounded up.
2. `drift(Duration::MAX)` saturates at `u64::MAX`.
3. Two samples of ±10 ms, 5 ms apart, read as their 15 ms overlap.
4. Eight wide samples after a narrow one push the narrow one out of the window.
5. A sample 1 s from a window of two samples faults `Drifted`, and the clock then reads from it alone.
6. After a failed resync, the reading's width is the window's bounds plus drift since each sample, not since the failure.
7. Three samples 100 s apart at 10 ppm with 1 ms bounds measure 0 to 20 ppm, an allowance of 50 ppm.
8. A system clock slewed against the unslewed clock, its offset cancelling the slew, measures the unslewed clock's rate.
9. One sample, samples too close to beat the drift limit, pairs that don't meet, and samples at one unslewed time each give the drift limit.
10. Eight samples 64 s apart give a 448 s baseline; 1,000 s after the newest, its bound grows by the allowance over 448 s and the drift limit over 552 s.
11. A property test wanders each node's rate by up to 10 ppm per window, with outages of up to five polls, and every reading contains actual time.
12. A rate that jumps 300 ppm within the baseline misses actual time, and the next resync gives `Drifted` and returns the allowance to the drift limit.
13. An answer aged 3,998,000 ns of unslewed time, 4 ms of actual time on an unslewed clock 500 ppm slow, grows by at least 2,000 ns. Three answers with actual time at their bounds' edge, then a 64 s outage on that clock, give a reading that contains actual time.
14. A clock 800 ppm fast or slow of actual time faults `Drifted` from the first resync that shows it, on every read and resync, and reads again once it's back within the limit. Each faulting read is counted, and `status()` shows the measured range.
15. Exact samples at 500,250 and −499,750 ppb don't break the limit, and at 500,251 and −499,751 ppb do, unless their bounds reach back to it.
16. Samples that still overlap, a step having widened the older ones, fault once they measure past the limit.
17. A sample 1 s from a window of one faults `Drifted` until the next sample.

#### Faults

1. Each fault a clock reports is counted by its kind in its status.
2. A window whose bound is past 1 s faults `Unsynchronized`.
3. A clock whose servers announce a leap second on the month's last day faults `Unsynchronized` once its reading's `latest` reaches the month's last second, whatever the leap's kind, and reads again after a resync past the leap, including one in an inserted leap's repeated second. A resync off by more than the leap's second, or in the other direction, faults `Drifted`. An announcement earlier in the month, or for a leap already passed, notes none. The end of the month is right across years, and in February of leap and common years, 2000 and 2100 included.

#### NTP arithmetic

1. A property test asserts Unix to NTP to Unix is within 1 ns, for times across both eras.
2. Times on both sides of 2036-02-07T06:28:16Z, when NTP's seconds wrap, read back in the right era.
3. Root delay / 2 + root dispersion, in 16.16 seconds, rounds up to whole nanoseconds, as does a precision: 2^−20 s is 954 ns.
4. A reply from a server 5 s ahead, 10 ms out, 30 ms back and held 2 ms, gives an offset of 4,990 ms and a round trip of 40 ms.
5. An exchange whose round trip is an odd number of nanoseconds still bounds the offset, and a property test asserts the bound holds every offset an exchange's timestamps allow.

#### NTP replies

1. A reply of 47 bytes, a client packet, a leap indicator of 3, stratum 0, stratum 16 and a precision of −5 or +127 are each refused with their reason. Stratum 15 and a precision of −6 are accepted.
2. A reply whose origin isn't the request's transmit time is refused.
3. A reply whose offset doesn't fit an `i64` is refused.
4. A server that doesn't answer within the timeout is skipped, and a sync where none answers fails.
5. A request is a version 4 client packet carrying its send time, and nothing else.
6. Over IPv4 and IPv6 loopback, a simulated server's time is read within its bound.
7. A datagram before the reply that isn't a server's reply, or answers another request, is skipped, and the reply is read.

#### Agreement

1. Four servers, one 100 s off with a small bound: the sync keeps the other three's range and names the falseticker.
2. Four servers, two of them wrong in different directions: the sync fails.
3. Ranges that touch at one point give a bound of 0, and an odd-width range rounds the bound up.
4. A property test asserts the kept interval runs from the lowest to the highest point a majority covers, and doesn't depend on the servers' order.
5. Four servers with two unreachable: two answers that agree still fail the sync, and the window stays as it was.
6. Two servers at [0, 10] and a liar at [9, 20] keep [0, 10], where RFC 5905's selection would keep [9, 10]. A property test asserts the kept interval holds a time any majority holds, whatever the rest answer.

#### The synchronizer

1. A sync with one server that never answers finishes within one timeout, not one per server.
2. A Kiss-o'-Death `RATE` reply doubles that server's interval, and it isn't asked again sooner, but never holds it past 1024 s.
3. A `DENY` server is asked again after 1024 s.
4. Three servers all kissed `DENY`: the next sync asks all three and reports them as overridden. Four servers with one kissed `RATE`: it is held, not overridden.
5. A server name that resolves to a new address on the next sync is asked at the new address.
6. The refresher calls `resync` every 64 s on paused time, each timed from the end of the last, and a failed resync leaves the window and the schedule as they were. A clock whose `refresh_interval` is a second is refreshed every second until it says 64 s again.

#### NTS

1. Against a local NTS server, key exchange gives cookies, and a query with one is answered and authenticated.
2. A reply with an altered byte, or a wrong tag, is refused.
3. A cookie is used once, and a fresh one from each reply replaces it.
4. Each address a name resolves to gets a request and cookie of its own.

#### Platform bounds

1. Linux: `TIME_OK` is synchronized, and `-1`, `TIME_ERROR`, `STA_UNSYNC` and `STA_PLL` are not.
2. Linux: `maxerror` in microseconds becomes the bound in nanoseconds, and an unreadable or negative `maxerror` is the 16 s phase limit.
3. Linux: `STA_UNSYNC` faults `Unsynchronized`, so a reading never claims the kernel's capped 16 s bound.
4. Linux: a model of chrony's rewrites of `maxerror` on packets from sources it doesn't select, after a 5 ms step chrony hasn't measured, leaves every reading that doesn't fault holding actual time.
5. Linux: the carry is held while any source with samples, offline or not, has a sample within 2 s and the step, rounded up to a second, of the step or before it, or chrony selects none, and released at the next reference update resting only on the sources checked. A source new to the watch, reads more than 2 s apart, or a new step restarts it.
6. Linux: `refresh` against a simulated chronyd holds a step until chrony has measured after it, and then releases it. A chronyd that doesn't answer keeps the carry, `refresh` fails, `ClockStatus` says how long it hasn't answered, and the watch starts again. `refresh_interval` is a second while a step is carried and chrony answers, and 64 s otherwise. A step or suspend no reading has seen is carried by the next `refresh`.
7. chrony: requests are padded to their reply's length and carry their index. A reply of another version, kind, command or sequence number, a short one and a refusal are each refused. An update is marked by `Last offset`, `RMS offset` and `Update interval`, and a change of `Ref time` or `Frequency` alone isn't one. A report says whether chrony selects a source, and names each source that has samples, and the age of each one's oldest sample, a reference clock's sourcestats matched by its refid. A report whose sources change while it reads is refused. Too many sources, a closed port and a silent chronyd fail.
8. Linux: a kernel timesyncd keeps, with `STA_PLL` set and a `maxerror` of 0, builds no `LinuxClock` and faults a running one, and a cross-check serves NTP's reading.

#### The cross-check

1. Overlapping readings serve the narrower, and readings that touch overlap.
2. A kernel reading 50 ms ahead or behind is widened over all of NTP's, which is served, and is widened once.
3. Linux: the widening reaches the far edge of NTP's reading plus `maxerror`, what may have slewed since it was read, and the moment's uncertainty, so a slew within them and any later `maxerror` keep actual time in the reading, and is carried until chrony has measured after it; NTP agreeing again doesn't release it, and a release with the two still apart is widened again.
4. Either clock faulting serves the other, which the status says, and both faulting gives the kernel side's fault.
5. `earliest` holds across a switch of clocks, a served reading short of the floor faults `Regressed`, and a `status()` neither widens nor raises anything.
6. An inserted leap that resets the `NtpClock`'s floor resets the cross-check's.
7. NTP syncs never less than 64 s apart however often `refresh` runs, `refresh_interval` ends when a sync is due, and chrony is read each second while a slow sync runs and a step is held.
8. A first sync that fails fails construction. On every platform, `SystemClock` in cross-check mode reads actual time.
9. A property test reads kernels honest and wrong: an honest one never faults, a wrong one misses by no more than the NTP reading's width, and `earliest` never steps back.
10. Linux: a release while a reading or a `status()` is under way leaves it as wide as before the release, and a step in the same gap adds to that.
11. Linux: a slew past `maxerror` between the kernel's read and the system clock's leaves actual time in the reading and in a `status()`, cross-checked or not.

#### Choosing the clock

1. `SystemClock::prime` with a simulated server as `fallback` reads actual time and waits it out on every platform.
2. A `SystemClock` over NTP takes a new sample on `refresh`.
3. `LinuxClock::prime` with a simulated chronyd succeeds when the kernel is synchronized and fails `Unsynchronized` otherwise; with a chronyd that doesn't answer it fails `ClockError::Chrony`.

#### Test clocks

1. `DevClock` reads 1, then 2. Started after 41, it reads 42.
2. `DevClock`'s `wait` until 9 moves its next reading to 10, and a later `wait` until 3 doesn't move it back.
3. `DevClock` stops at `u64::MAX` rather than overflowing, whether counted or waited there.
4. `ManualClock` holds a wait while `earliest` is at or before `until`, and releases it once `earliest` passes.
5. A fault set on `ManualClock` ends a wait and every reading until it is set again.

#### Platforms

1. Linux, with chrony synchronized, primes a `LinuxClock` whose reading contains the system time, prints the kernel's `maxerror`, refreshes it from chrony, and `SystemClock::prime` with no fallback takes it. The fallback when chrony stops is covered by the unit tests on the kernel's status and on a simulated chronyd.
2. Linux, with chrony synchronized, reads chrony's `sources` and `sourcestats` reports and finds that it selects a source.
3. Linux syncs an `NtpClock` from the public NTS servers and reads within its bound.

#### Fuzzing

1. A `cargo-fuzz` target runs the NTP reply parser on arbitrary bytes and send and receive times.
2. A property test runs it in CI. It never panics or aborts.
3. `cargo-fuzz` targets run the NTS key exchange response parser, the extension field parser, and reply verification on arbitrary bytes, and CI runs each. None panics; a response or reply leaves at most eight cookies; the fields found account for every byte. Reply verification also runs on plaintexts sealed with the association's key, so the cookie parsing behind the authenticator is reached.
4. A `cargo-fuzz` target runs chrony's reply decoder on arbitrary bytes, as each of the four reports the client reads, and CI runs it. It never panics.

#### Mutation testing

1. `cargo mutants` leaves no surviving mutant in `wall.rs`, `time.rs`, `ntp/`, `linux.rs` and `crosscheck.rs`.

## References

- Keith Marzullo. *Maintaining the Time in a Distributed System.* PhD thesis, Stanford University, 1984. Intersecting intervals from several time sources, and rejecting the ones that don't agree.
- David L. Mills, Jim Martin, Jack Burbank and William Kasch. *Network Time Protocol Version 4: Protocol and Algorithms Specification.* RFC 5905, IETF, 2010. The four timestamps, root distance, precision in the peer dispersion (§8), the clock filter's window of samples, and the leap indicator (§7.3).
- Denis Reilly, Harlan Stenn and Dieter Sibold. *Network Time Protocol Best Current Practices.* RFC 8633, BCP 223, IETF, 2019. Servers announce a leap second only on the last day of the month, and clients poll at least daily (§3.7).
- Daniel Franke, Dieter Sibold, Kristof Teichel, Marcus Dansarie and Ragnar Sundblad. *Network Time Security for the Network Time Protocol.* RFC 8915, IETF, 2020. NTS key exchange, cookies and authenticated NTP.
- James C. Corbett et al. "Spanner: Google's Globally-Distributed Database." *OSDI*, 2012. A clock that reads an interval containing actual time, and a wait until a time is certainly past.
- chrony, <https://chrony-project.org>. An NTP implementation that measures the clock's drift rate and keeps the kernel's error bound current.
- AWS ClockBound, <https://github.com/aws/clock-bound>. A daemon that publishes a clock's bound as an earliest and a latest time, the same shape as a reading.
