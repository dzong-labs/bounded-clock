---
title: The clock
type: specification
summary: "A clock reading brackets actual time between an earliest and a latest nanosecond; a wait on a reading resolves once the clock's earliest time has passed its latest."
status: evolving
---

# The clock

A clock never knows actual time, only a reading that brackets it. Times are `Nanos`, nanoseconds since the Unix epoch in a `u64`, which lasts until about the year 2554.

## The port

`Clock`, re-exported from the crate root, has two methods:

- `now()` returns a `Reading { earliest, latest }`, or a `ClockFault` when the clock can't be trusted. Actual time is at or past `earliest` and not past `latest`. `Reading::width()` is `latest − earliest`. On `NtpClock`, [`earliest` never steps back](#the-floor).
- `wait(reading)` resolves once the clock's `earliest` time is past `reading.latest`, so actual time is certainly past it, or with the fault that stopped the wait. On `NtpClock` it needs a tokio runtime with timers enabled and panics without one ([#112](https://github.com/dzong-labs/bounded-clock/issues/112)), an accepted exception to the rule that the library never panics.

A caller that orders events across machines stamps each with a reading's `latest` and waits on the reading before it reports the event done:

1. Take `reading = now()`.
2. Stamp the event with `reading.latest`.
3. `wait(reading)`.
4. Report the event done.

Actual time is not yet past the stamp when it is taken, and is past it once the wait resolves. An event that starts after another is reported done therefore takes a later stamp, from any clock whose reading contains actual time. `wait` reads the clock itself rather than sleeping a reading's width, so work done between steps 1 and 3 counts toward the wait. It ends by the time actual time is past `reading.latest` by the width of the reading it last slept on, plus the slack `σ` of A10, G5 in [assume-guarantee](../assume-guarantee.md). A caller that waits past another writer's stamp builds a `Reading` whose `latest` is the stamp. That bound is for a reading this clock gave, not one a caller built.

Stamps need not be unique. Two events stamped with the same time overlapped.

## Faults

A clock refuses a reading rather than give one that may miss actual time. A caller that can't get a reading can't stamp until the clock recovers.

- `Jumped { by }`: the system clock moved more than 10 ms against the monotonic clock since an `NtpClock`'s sample, as when a time service steps the clock, or a virtual machine is paused and its system clock counts the pause or is stepped right after it. The clock stays faulted until a fresh sample. A sync that finds such a move between a request and the moment it stores its sample fails with this fault, and takes no sample.
- `Drifted`: a new sample doesn't overlap the window, so the clock drifted faster than its allowance, and the window restarts from the new sample; or the window [measures](#the-window) the unslewed clock past the drift limit, and every reading and resync faults until it no longer does.
- `Unsynchronized`: the bound grew past 1 s, the most a wait should take, the host was [suspended](#suspends) since the sample, or a [leap second](#a-sync) may lie within the reading. A sync that may span a leap, or fall in its last second, fails with this fault and takes no sample.
- `Regressed { by }`: the clock's reading ends short of an `earliest` it already gave, so one of the two misses actual time. `by` is how far the reading's own `earliest` is behind it. See [the floor](#the-floor).

## The floor

Left to itself, a reading's `earliest` steps back on a healthy host: a step of the system clock either way widens a reading, and a window drops its narrowest sample or raises its drift allowance. Each `NtpClock` therefore keeps a floor, the highest `earliest` it has given, and raises each reading's `earliest` to it. `latest` is left as it is. The floor is read and written under the lock the reading's clocks are read under: a reading whose clocks were read before the lock could be older than one already given, and fault a healthy clock.

A reading whose `latest` is short of the floor faults `Regressed`. The clock then stays faulted until a reading's own `earliest` reaches the floor: a `latest` past it isn't enough, since the floor may still be past actual time. A fault lasts about the size of the error that raised the floor, so a wrong reading an hour ahead faults the clock for an hour, or until it is restarted. A `Drifted` window restart keeps the floor, since either the old samples or the new one may be the wrong one.

Nothing resets the floor. Unix time repeats a second at an inserted leap, but the clock faults from before that second until [a sync](#a-sync) certain to have begun after it, so no `earliest` it gave is ahead of actual time once it reads again.

The floor has a limitation. An `earliest` that was wrong, but short of every later `latest`, is given again until the clock's own `earliest` passes it, and nothing faults. A contradiction is caught only by a `now()` whose `latest` is short of the floor, since `status()` keeps no fault: if a resync moves the window behind the floor and `now()` isn't called until `latest` has passed it, that call returns `Ok` with `earliest` at the floor. So a reading rests on the clock's assumptions having held since it was built, not only at the reading.

`DevClock` never steps back as it is, and `ManualClock` gives what it is set to.

## Time sources

A clock reads four clocks from a `TimeSource`: the system clock, which a time service may step or slew; a monotonic clock, which never steps but may be slewed with the system clock; an unslewed clock, which never steps and no time service adjusts; and an awake clock, which is the monotonic clock less the time suspended. The monotonic and unslewed clocks count a suspend only as well as the platform [puts it](#suspends). `OsTime` is the operating system's. On Linux its monotonic clock is `CLOCK_BOOTTIME`, which a time service slews along with `CLOCK_REALTIME`, chrony by up to 83,333 ppm at its default, its awake clock is `CLOCK_MONOTONIC`, and its unslewed clock is `CLOCK_MONOTONIC_RAW` plus the time suspended, `CLOCK_BOOTTIME` less `CLOCK_MONOTONIC`. The unslewed clock is meant never to go back, but the OS clocks under it can where cores disagree: in a WSL2 VM on one development PC, reads of `CLOCK_MONOTONIC`, `CLOCK_BOOTTIME` and `CLOCK_MONOTONIC_RAW` ordered across CPUs each went back by about 9.1 µs. A moment that changes cores can then read as a suspend. The clock makes no allowance for it: this is taken for a fault of that PC, E59 in [assume-guarantee](../assume-guarantee.md), and the clock is sound where cores agree. Elsewhere all three are `Instant`, so no suspend is told, and one shows only as a jump, if at all. Cores can read `Instant` apart, 9.1 µs on one Windows PC, so `OsTime` gives the highest it has read. That stops it going back, not the disagreement: a sample taken on a core ahead and read on one behind ages short by up to that much, and a reading whose bound is narrower can miss actual time. Nor is there a limit to what it holds: if `Instant` fell by an hour, the clocks would stand still until it passed the highest again. An `NtpClock` would fault `Jumped` once the system clock had moved past the jump limit, and again after each resync. Until then, a sync made meanwhile measures no round trip, so its readings can miss actual time by about half of one. A source must say what its unslewed and awake clocks are: neither defaults to the monotonic one. `ManualTime`, behind the `test-util` feature, lets a test pass time on every clock, slew the system and monotonic clocks against the unslewed one, step the system clock alone, or suspend, adding a counted time to every clock but the awake one.

`moment()` reads the unslewed clock and then the system clock between two readings of the monotonic clock, and takes the monotonic time as their middle. The gap between the two is the moment's uncertainty. A composed unslewed value may fall short of the clock at its last read by no more than the time since its first, so it is short of the clock at the system clock's read by no more than the uncertainty. It tries up to three times for a gap of 1 ms or less, and keeps the narrowest. A thread descheduled between the reads widens the reading by that uncertainty instead of reporting a jump.

After a sample, actual time is read off the unslewed clock, so neither a step nor a slew of the system clock moves it. The system clock is compared with the monotonic clock, which a slew moves with it, for a step, between a sample's moment and a reading's, and between a request's moment and the moment a sync stores its sample. A step of up to 10 ms, plus the uncertainty of the two moments it was measured between, widens the bound by its size and that uncertainty. A larger one is a jump. A pause the monotonic clocks miss shows only in that move, and two things hide it. A reading can then miss actual time without a fault, a known limitation, A6 in [assume-guarantee](../assume-guarantee.md):

- The system clock misses the pause too, as when a virtual machine is paused with every clock in it, and is then left behind or slewed right (E58).
- The system clock steps or slews back against actual time across the same span, by more than the drift allowance less what the monotonic clock counted beyond the unslewed one (E39).

The jump check also excuses, on every platform, a divergence within twice the drift limit since the sample, though it still widens the bound. That is for a platform whose monotonic clock isn't slewed with the system clock.

### Suspends

On resume the kernel adds its estimate of the time slept to the system clock and to `CLOCK_BOOTTIME` alike, so the jump check sees nothing, and nothing bounds the estimate's error: an RTC read in whole seconds, or one that drifted, can put the sleep over a second wrong. So no sample is read across a suspend.

The time suspended, the monotonic clock less the awake one, changes only at a resume. A moment reads the awake clock before and after each of its monotonic reads, so it has a value the time suspended was no more than before its system clock read, and one it was no less than after. Two moments differ for certain where one's lower value is past the other's upper one. A thread preempted between the reads only moves the two apart, so where cores agree on the clocks this never happens without a suspend. With the reads run together they are tens of nanoseconds apart. A moment with them more than 1 ms apart is retried, as one with its monotonic reads apart is.

`NtpClock` faults `Unsynchronized` until a sync after the suspend, which drops the older samples without faulting `Drifted`. A sync in which a suspend fell between a request and the storing of its sample fails. The next sync comes as scheduled, so a resync is at most 64 s after the resume.

Two things aren't told, and readings can then miss actual time without a fault: a sleep the kernel adds nothing for, E56 in [assume-guarantee](../assume-guarantee.md), and a sleep that adds less than the time a preempted moment's reads are held apart.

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

An answer is measured against the moment its request went out. T4 is that moment's system clock plus the unslewed time to a moment taken on receipt, plus that moment's uncertainty, so a step of the system clock during the exchange doesn't skew the round trip. T4 is early only by a pause during the exchange, which the unslewed clock doesn't count. Each answer then moves to the moment the sync stores its sample: actual time follows the unslewed clock, so a move of the system clock in between moves the offset, not actual time, and the bound grows by the drift limit over the unslewed time between, as [the window](#the-window) says.

The span from the request to that moment is checked as the span from a sample to a reading is, for [a step or pause](#time-sources) and for [a suspend](#suspends). Without the check, a pause after a server had stamped its reply would be taken out of the offset and lost. A pause during the exchange also leaves T4 short by the pause; widened for the pause, the answer's range still holds actual time. A fault in any answer's span fails the whole sync, since dropping only those answers could take honest ones out of the majority, and each server's schedule still takes its reply.

The offset is measured against the line the request moment draws, its system clock at its unslewed value and advancing with the unslewed clock. The unslewed clock is read before the system clock, so the request leaves at or past the line's system time: T1 can only be early, as T4, but for a pause, can only be late. Either lengthens the round trip, moving the offset by half the error and widening the bound by as much, so the interval grows on one side and still contains actual time. The stored moment's uncertainty needs no term of its own: reading the sample takes that moment's system and unslewed clocks out again, leaving the request's line, the offset and the unslewed time since. Both moments' uncertainty still enters through the check on the span. The uncertainty of the moment a reading is taken at, which its unslewed value may be short by, widens the reading through the jump check.

A leap second any agreeing server announces is noted in the sync's report, which lists each kind announced. A false leap costs reads from the end of the month until the next sync, and longer while syncs fail; a missed one leaves readings a second off, so one honest server is enough. The leap indicator warns of a leap "in the last minute of the current month" (RFC 5905 §7.3), and "it is RECOMMENDED that NTP servers wait until the last day of the month before broadcasting leap seconds" (RFC 8633 §3.7). An announcement therefore counts only when the earliest the sync can have begun falls on that day, so never for a leap certainly past as it began. The same section asks that clients poll at least every 24 hours so the notice isn't missed; the refresher syncs every 64 seconds, and a day of failed syncs is an alert in its own right. For a leap to be handled, a sync that hears of it must come before the clock's readings or actual time reach the month's last second, A7 in [assume-guarantee](../assume-guarantee.md).

Each reply's range holds actual time as its request was sent, but moving it to the moment the sample is stored follows the unslewed clock, which a leap second doesn't repeat or skip as Unix time does. So a sync judges leaps from the whole span it took. It may have begun as early as the median of the replies' lower ends as sent, less the unslewed time from the first request to the stored moment, what that clock may miss of it, and a second, and ended as late as the median of their upper ends at the stored moment. The median is no further out than some honest reply, whatever the sample the replies agree on. A leap is past when the month's end is at or before that start, whatever the leap's kind. What the unslewed clock may miss is its drift over that time, at the drift limit, and a pause, which shows only in the system clock. The jump check lets a pause through up to what it widens the sample by: the move it sees and both moments' uncertainty. So the drift and the widest of the replies' widenings are taken off, and the second is margin beyond them. A slow clock read can widen by seconds, so the second alone wouldn't cover it.

Once a leap is noted, a reading whose `latest` reaches the month's last second faults `Unsynchronized`. A sync that may have reached that second fails with the same fault and takes no sample, and keeps the leap noted, even when it is the first to hear of it; a clock being built by such a sync fails to build. Where that sync is past an earlier leap still noted, it keeps the earlier one instead: the window's samples are from before it, and it faults every reading from them that the later one would. The first sync certain to have begun past the leap clears it. Its sample is compared with the window both as the window is and moved by the second the leap moves Unix time: back for an inserted second, which Unix time repeats, forward for a deleted one. One that agrees once moved replaces the window, whether the system clock stepped or slewed through the leap. One that agrees only as the window is keeps it, as after a leap announced that never came. One that agrees neither way faults `Drifted`. A leap once cleared isn't noted again, though servers still announce it. A sync announcing the other kind for the same month joins the leap pending, so later syncs can't flip its direction. When agreeing servers announce both kinds, a sync past the leap may move the window either way, so a server announcing the wrong kind can't hide the real one.

So around a leap, readings fault from a second and their width before the month's end until the first sync begun past it by a second, its bound, its own duration, and what the unslewed clock may have missed of that, the drift and the widest widening: at a 64 s poll, about 70 s after, and the time two syncs take, while syncs succeed. A slow clock read widens by as long as it takes, so it can add seconds.

Server names are resolved on every sync, so a pool's addresses can change. A lookup runs on a thread of its own, since a system lookup can't be interrupted. A query that finds a lookup of its name still running waits on it, within its own deadline, rather than starting another. A lookup running longer than a poll is taken to be stuck, and the next query starts a fresh one beside it, up to three threads a name in each server list, so one stuck lookup doesn't silence a server and a resolver that hangs can't hold more than three threads a name in a list. A lookup whose resolver panics, or that the system can't start a thread for, fails that query alone, and any query waiting on it, each with its own reason. Every address a name resolves to is tried in turn, each with an equal share of the time left, so a dead address doesn't starve a working one. Each gets a request of its own, with its own send time and, over NTS, its own cookie and identifier. A datagram that isn't a server's reply to the request, such as a stray or forged one, is skipped rather than ending the query. Resolving, connecting, sending and receiving all count against a query's 1 s.

A server that answers Kiss-o'-Death is asked less often, as it requests. A kiss over NTS is honored as written. A kiss over plain NTP isn't authenticated, and an attacker on the path can forge one, so it is honored within limits:

- It holds a server for at most 1024 s, `DENY` and `RSTR` included.
- A raised poll halves back toward 64 s with each answer.
- When fewer than three servers are askable, the sync asks held servers anyway, those whose holds end soonest, and reports them as overridden.

### The window

The clock keeps a window of the last eight samples. A sample's bound grows by the drift allowance from the moment it was taken, so an old sample stays valid but loosens.

The drift limit is 500 ppm of actual time: over any span, the unslewed clock counts within 500 ppm of the actual time that passed. A bound grows over unslewed time, which may count that much slow, so 1 s of unslewed time can stand for 1 s / (1 − 500 ppm) of actual time, and the limit per unit of unslewed time is 500 ppm / (1 − 500 ppm): 500.251 ppm, rounded up. Growing at 500 ppm of unslewed time would fall short by 0.25 ppm, 16 µs over a 64 s poll. The clock intersects the window, so one exchange with a slow round trip doesn't widen the bound. A sample that doesn't overlap the window is a `Drifted` fault, and restarts the window.

The allowance is measured from the window. Each sample gives actual time less the unslewed clock, `e = wall + offset − unslewed`, so any two samples bound the unslewed clock's rate against actual time, per unit of unslewed time, to `((eⱼ − eᵢ) ± (bᵢ + bⱼ + uᵢ + uⱼ)) / (unslewedⱼ − unslewedᵢ)`, where `b` is a sample's bound and `u` its moment's uncertainty, rounded outward. The rate lies where every pair's range meets. The allowance is the larger end of that range plus half, plus 20 ppm, capped at the drift limit. Neither the system clock's rate nor a slew enters: `wall + offset` is actual time whatever the system clock does, and no time service adjusts the unslewed clock. The measure is of the oscillator as the kernel calibrated it, which a time service's correction of the frequency doesn't reach, so the allowance holds the oscillator's whole error.

A range that lies wholly outside the drift limit proves A5, or a sample's bound, broken. Actual time less unslewed time, per unit of unslewed time, stays within −499.750 and +500.250 ppm under A5, so a range faults when its low end is past 500,250 ppb or its high end below −499,750 ppb: the range is rounded outward and the limits inward, so no clock within A5 faults this way. A range that touches a limit doesn't fault. `now()` and `resync()` then fault `Drifted`, so a refresher's report shows it, and `status()` keeps showing the measured range. The window isn't restarted while it measures past the limit, even by a sample that doesn't overlap it: the fresh sample alone would be unmeasured, and read actual time wrongly again. It takes new samples as usual, and the clock reads again once they and the older ones no longer measure past the limit, by leaving no rate in common or by the older ones leaving the window. The first samples after a sync or a restart, a range too wide to exclude the limit and pairs that don't meet show nothing. So a host past the limit can escape the fault, and its readings can miss actual time until the next sync, or longer where [the floor](#the-floor) carries a wrong `earliest`: when its rate varies so much that the pairs don't meet, as at 800 then 900 ppm with 1 ms bounds and 64 s between samples, which restarts the window; and when a step of its system clock past the jump limit, or a leap that restarts the window, drops the older samples.

The measure assumes the rate holds steady across the window, about eight minutes, and wanders within the floor during a read, A11 in [assume-guarantee](../assume-guarantee.md). The margin and floor cover the slow change that temperature brings, and a sudden change shows as a `Drifted` sample, which restarts the window unless the window measures past the limit. The measured allowance holds only over the window's baseline, from its oldest sample to its newest. Past the baseline, as in a sync outage, the bound grows at the drift limit. With fewer than two samples, or pairs whose ranges don't meet, the allowance is the drift limit. The jump check excuses, on every platform, a divergence of the system clock from the monotonic clock of 500 ppm of monotonic time, each way, twice over, whatever the allowance.

`now()` returns actual time where the window's samples meet. It never touches the network. The system clock itself is never set.

### Resync

`resync()` takes a new sample into the window. When the servers can't be reached, the window stays as it was and its bounds keep growing. A refresher calls it every 64 seconds, NTP's shortest standard poll, and passes each result to a report callback; it times the next from the refresh's end, so a period is 64 s and the time the refresh took; a server held by Kiss-o'-Death sits out on its own schedule. At that rate drift adds about 32 ms between syncs at the drift limit, and a few milliseconds at a measured allowance.

### NTS

Network Time Security, RFC 8915, authenticates NTP. A TLS 1.3 handshake on TCP port 4460 agrees keys and hands the client cookies. Each query, still over UDP port 123, then carries a cookie and an authentication tag, and a forged or altered reply is dropped. NTS doesn't prevent delay, but a delayed reply has a longer round trip, which the bound already counts. NTS replaces the transport; the offset, bound, sync and window stay as they are.

A key exchange finishes within 5 s in all, counting resolving and connecting, and every socket read and write; its response is refused past 64 KiB. The client keeps at most eight cookies, and refuses one whose field passes 1,024 bytes, so a request carrying a cookie and seven placeholders fits the 9,216-byte datagram macOS sends by default. A failure of the protocol is a `ClockError::Nts` whose `NtsError` names it: a response too long, a refusal with the server's error code, an unknown critical record, no agreement on NTPv4 with AES-SIV, no cookies, cookies too large for a request to carry, an invalid host name, checked before any lookup, or an invalid trusted certificate, a TLS error, including one the handshake raises, no cookie left, no randomness from the system, a request that couldn't be sealed, or an `NTSN` NAK. A query whose thread panics fails for its server alone, as `ClockError::Panicked`. A reply that doesn't verify is skipped, and the client waits for one that does until the query times out. A reply is read whole, up to the largest datagram, however large the server's cookies. A server forgets its cookies with an `NTSN` Kiss-o'-Death, which comes unauthenticated: the client honors it only when it echoes the request's unique identifier, and then repeats the key exchange.

`Servers::nts` names NTS servers, checked against Mozilla's roots or, with `trusting_only`, a private root, and fails if TLS 1.3 can't be set up; `Servers::new` names plain NTP servers. Each server keeps its own roots, resolver and deadline, so lists joined with `and` keep theirs. A list can mix both, but a production list is all NTS. `Servers::answering_within`, behind `test-util`, sets the deadline of each query to the servers listed so far, 1 s by default: resolving, sending and the reply all count against it. A test over real sockets waits longer, so a slow reply on a loaded machine doesn't fail the sync.

`Servers::on_network`, also behind `test-util`, asks the servers listed so far over a `Network` the test scripts, in place of sockets: what arrives for each datagram or for the bytes of a TCP connection, after what delay, and which lookups outlast their deadline. Unless `resolving_with` gives a resolver, a server's name must be an address: the system's resolver isn't asked. Each query has its own time, from zero, which only the delays and timeouts of its own exchanges pass, so a query's result depends on its script alone and no real time passes. This time is apart from the [time source](#time-sources)'s, which a script moves itself.

## Clocks

`NtpClock` is the production clock. `NtpClock::prime(servers)` syncs from the servers before it can give a reading, and fails if it can't; it returns the clock, not a reading. `NtpClock::prime_with` also takes the [time source](#time-sources).

The other two are for tests:

- `DevClock` is a counter with `earliest` equal to `latest`, for a single process. Each reading is one nanosecond past the last, and its waits never sleep.
- `ManualClock`, behind the `test-util` feature, is set by hand to a reading or a fault. A test can hold a wait and then release it.

## Status

`status()` on `NtpClock` gives a `ClockStatus` for metrics: the reading's width, the current fault if any, counts of each fault kind since start, the time since the newest sample, the failed syncs, the last sync's report, and the measured drift range, the allowance and its baseline. It comes from the same samples as the width and fault. It doesn't take a reading, so it never counts a fault or raises or latches [the floor](#the-floor): its width and fault are what `now()` would give. Exporting it, and alerting on it, belong to the service that runs the clock. The refresher's report callback carries each refresh's result.

## Deployment

Production runs on Linux 3.2 or later, the oldest kernel Rust's standard library supports. Each of these has `CLOCK_BOOTTIME`, added in 2.6.39, and `CLOCK_MONOTONIC_RAW`, added in 2.6.28. Other platforms are for development. The clock needs no time service on the host.

- The host reaches at least three servers from independent operators: outbound UDP 123 for queries and TCP 4460 for NTS key exchange. A task on ECS on Fargate needs a NAT gateway or a public IP to reach them over IPv4.
- Internet servers give bounds of tens of milliseconds, and the bound grows by up to 32 ms between syncs until the window has measured its drift, so a wait on a fresh reading takes tens of milliseconds.
- Amazon Time Sync at `169.254.169.123` smears leap seconds, so it isn't mixed with the servers above.

## Required tests

A clock whose reading misses actual time reverses the order of stamps without an error. Its tests therefore cover a clock that is wrong, stepped, paused or lied to, as well as one in good order. Each class below is required.

1. **Readings.** Every reading has `earliest` at or before `latest`, contains actual time, and saturates rather than wraps at both ends of `u64`. A bound past 1 s faults.
2. **Waits.** `wait` resolves only once `earliest` is past the waited reading's `latest`, takes another sleep when the bound grows during one, returns at once when that is already past, ends within the width of the reading it last slept on, and ends with a fault the clock reports.
3. **Real-time order.** Across simulated nodes whose clocks err anywhere within their bounds, an event that starts after another is done gets a later stamp.
4. **Steps and pauses.** A step within the allowance widens the reading, a larger one faults, a suspend faults until it is measured, and a thread descheduled between clock reads widens the reading rather than faulting.
5. **Drift and the window.** A sample's bound grows by the allowance over the time since it was taken, measured from the window within its baseline and the drift limit past it, or the drift limit when the window can't measure. A rate that wanders within the floor keeps actual time in every reading; a sudden change gives `Drifted`. The window reads where its samples meet, holds eight, and restarts on a sample that disagrees. A failed resync keeps the window.
6. **Faults.** Each fault is reported where [Faults](#faults) says, and counted by kind.
7. **NTP arithmetic.** Timestamps convert between NTP and Unix time to the nanosecond in both eras, and offset, round trip and root distance follow [NTP](#ntp).
8. **NTP replies.** Each refusal: an unsynchronized server, a precision coarser than 2^−6 s (15.6 ms, the coarsest common tick), and an offset out of range. A datagram of the wrong length, not in server mode, or answering another request is passed over, unless NTS authenticated it, when it is refused. A server's clock that runs backwards gives no negative round trip.
9. **Agreement.** The interval a majority covers is kept, a liar whose range overlaps the rest widens it rather than moves it, falsetickers up to the tolerance are dropped, and more fail the sync, as do fewer than three answers.
10. **The synchronizer.** Parallel queries, Kiss-o'-Death, re-resolution, the leap indicator, and the refresher's interval and backoff.
11. **NTS.** Key exchange, cookies, and refusal of a forged or altered reply.
12. **Test clocks.** `DevClock` counts one past its last reading, never waits, and starts after a given time. `ManualClock` holds a wait until it is set past the reading's `latest`, and a fault ends it.
13. **Platforms.** A workflow, run weekly and by hand, syncs the clock over NTS from the public servers, on Linux.
14. **Fuzzing.** `cargo-fuzz` targets, and a property test in CI, assert the NTP reply parser and the NTS parsers never panic on arbitrary input.
15. **Mutation testing.** `cargo mutants` leaves no surviving mutant in the clock arithmetic.

Classes 3 and 4 drive the clocks through `ManualTime`.

Tests are deterministic: a test reads none of the machine's clocks, never sleeps and doesn't depend on timing, but drives the clocks through `ManualTime` or scripted reads, and the servers through `Network`. The test against public servers is apart. These don't keep the rule:

- Something has to test the real network: an NTP sync over IPv6 and an NTS sync over IPv4 run on localhost sockets, each query's deadline 10 s while the key exchange keeps its 5 s, and a test in `src/net.rs` connects over localhost to read back the timeouts set on a socket, without waiting.
- One `ManualTime` test races two threads until a hundred of its moments have overlapped an advance, and TLS checks certificates against the system clock.

### Cases

The cases each class covers, at minimum.

#### Readings

1. A property test over samples, moments and elapsed times asserts `earliest <= latest`, and that a modeled actual time within the sample's bound plus drift lies between them.
2. A reading near zero saturates `earliest` at 0, and one near `u64::MAX` saturates `latest` at `u64::MAX`.
3. A bound of exactly 1 s gives a reading, and one past it faults `Unsynchronized`.
4. `earliest` holds when a raw reading's steps back, for each cause [the floor](#the-floor) names.
5. A reading short of the floor faults `Regressed`, stays faulted until its own `earliest` reaches the floor, and a `status()` changes none of that.
6. No sync at a leap resets the floor, inserted or deleted.
7. A reading holds the floor's lock while its clocks are read.

#### Waits

1. A wait on a reading whose `latest` equals `earliest` now sleeps at least 1 ns.
2. A wait on a reading already passed resolves without sleeping.
3. With a test clock whose bound grows during a sleep, `wait` sleeps again and resolves only once `earliest` is past the reading's `latest`.
4. After `wait(reading)` resolves, `now().earliest` is past `reading.latest`, for each clock.
5. A fault set while a wait sleeps ends the wait with that fault.
6. A wait ends within the width of the reading it last slept on, plus the timer's rounding, when a sync narrows or widens the bound during a sleep, and for scripted readings of any width.

#### Real-time order

1. A simulation runs several nodes, each with a clock offset anywhere within its bound and drifting at up to 500 ppm of actual time, and random histories of overlapping and sequential events. For every pair where one event starts after the other is done, the later event's stamp is greater.
2. The same simulation with one clock outside its bound finds a reversed pair.
3. The simulation runs on paused time with a fixed seed, and a failure prints the seed.

#### Steps and pauses

1. An `NtpClock` on `ManualTime`, stepped 5 ms forward or back, reads actual time with its bound widened by 5 ms.
2. Stepped 20 ms, it faults `Jumped` with the step's size and sign, and reads again after a fresh sample.
3. A suspend of any length, as little as 1 µs, that the kernel counts short faults the clock `Unsynchronized`, wherever in a reading, a moment or an exchange it falls, until a sync after it, and the reading then contains actual time. A moment preempted between any two reads doesn't fault.
4. A moment whose monotonic reads are far apart is retried up to three times, keeps the narrowest, and excuses that much step.
5. A system clock before the Unix epoch reads as 0 without a panic.
6. A step of the system clock by 5 ms either way during a sync leaves the reading containing actual time, with its bound widened by 5 ms. A step of 50 ms fails the sync with `Jumped`, and the next sync reads actual time.
7. An answer moves to a later moment by the unslewed time between, less the system clock's movement, and saturates past an `i64`. Its bound is widened by the system clock's move against the monotonic clock and both moments' uncertainty, and past the jump limit it faults `Jumped`.
8. Slews of 9,375 to 83,333 ppm either way, over 1 to 11 s, leave an `NtpClock`'s reading containing actual time, before and after a resync, and leave the measured drift and the sample's age alone.
9. A property test slews the system and monotonic clocks by up to 101,000 ppm against an unslewed clock within A5, and every reading that doesn't fault contains actual time.
10. A step back within the drift allowance over a pause the clocks miss, after the unslewed clock has used the allowance up, misses actual time, as A6 says.
11. On Linux, `OsTime` asks each method's own clock, and its unslewed clock reads `CLOCK_MONOTONIC_RAW` plus the longest time suspended seen, so a read held up between the others doesn't take it back. Elsewhere, an `Instant` that steps back leaves each clock at its highest, and tells no suspend. CI runs only on Linux, so it tests the clamp itself, and a run off Linux tests that `OsTime` uses it.
12. A reply received while the composed unslewed read comes out short isn't stamped before it came.
13. A source whose monotonic, unslewed or awake clock goes back, alone or together, within a moment, after a sample, after a reading, during a sync or between syncs, never moves `earliest` back, and never leaves a reading further from actual time than it went back.
14. A pause of 5 or 10 ms that only the system clock counts, after the servers have stamped their replies or before, leaves the reading after the sync containing actual time, widened. One of 50 ms fails the sync with `Jumped`, counted in `failed_syncs` and among the clock's faults, the window is left as it was, and the next sync reads actual time.
15. One answer whose span faults fails the whole sync, and a kiss among the other replies is still reported.
16. A property test puts pauses anywhere in an exchange and the storing of its sample, with a step of the system clock, and the sample contains actual time or faults.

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
3. A clock whose servers announce a leap second on the month's last day faults `Unsynchronized` once its reading's `latest` reaches the month's last second, whatever the leap's kind, and reads again after a resync certain to have begun past the leap. A sync that may span a leap, or fall in its last second, fails and takes no sample, when the clock is built or resynced, however late a silent server leaves it, and whichever side of the leap a faulty server pulls the sample. A resync off by more than the leap's second, or in the other direction, faults `Drifted`. An announcement earlier in the month, or for a leap already passed, notes none. A property test syncs two clocks at random around a leap of either kind, and every reading contains actual time, `earliest` never steps back, and no reading of either ends short of a moment one has passed. The end of the month is right across years, and in February of leap and common years, 2000 and 2100 included, and on every day before July 2554. Past that the end of the month saturates at the last `Nanos`.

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
6. The refresher calls `resync` every 64 s on paused time, each timed from the end of the last, and a failed resync leaves the window and the schedule as they were.

#### NTS

1. Against a local NTS server, key exchange gives cookies, and a query with one is answered and authenticated.
2. A reply with an altered byte, or a wrong tag, is refused.
3. A cookie is used once, and a fresh one from each reply replaces it.
4. Each address a name resolves to gets a request and cookie of its own.

#### Test clocks

1. `DevClock` reads 1, then 2. Started after 41, it reads 42.
2. `DevClock`'s wait on a reading ending at 9 moves its next reading to 10, and a later one on a reading ending at 3 doesn't move it back.
3. `DevClock` stops at `u64::MAX` rather than overflowing, whether counted or waited there.
4. `ManualClock` holds a wait while `earliest` is at or before the waited reading's `latest`, and releases it once `earliest` passes.
5. A fault set on `ManualClock` ends a wait and every reading until it is set again.

#### Platforms

1. Linux syncs an `NtpClock` from the public NTS servers and reads within its bound.

#### Fuzzing

1. A `cargo-fuzz` target runs the NTP reply parser on arbitrary bytes and send and receive times.
2. A property test runs it in CI. It never panics or aborts.
3. `cargo-fuzz` targets run the NTS key exchange response parser, the extension field parser, and reply verification on arbitrary bytes, and CI runs each. None panics; a response or reply leaves at most eight cookies; the fields found account for every byte. Reply verification also runs on plaintexts sealed with the association's key, so the cookie parsing behind the authenticator is reached.

#### Mutation testing

1. `cargo mutants` leaves no surviving mutant in `wall.rs`, `time.rs` and `ntp/`.

## References

- Keith Marzullo. *Maintaining the Time in a Distributed System.* PhD thesis, Stanford University, 1984. Intersecting intervals from several time sources, and rejecting the ones that don't agree.
- David L. Mills, Jim Martin, Jack Burbank and William Kasch. *Network Time Protocol Version 4: Protocol and Algorithms Specification.* RFC 5905, IETF, 2010. The four timestamps, root distance, precision in the peer dispersion (§8), the clock filter's window of samples, and the leap indicator (§7.3).
- Denis Reilly, Harlan Stenn and Dieter Sibold. *Network Time Protocol Best Current Practices.* RFC 8633, BCP 223, IETF, 2019. Servers announce a leap second only on the last day of the month, and clients poll at least daily (§3.7).
- Daniel Franke, Dieter Sibold, Kristof Teichel, Marcus Dansarie and Ragnar Sundblad. *Network Time Security for the Network Time Protocol.* RFC 8915, IETF, 2020. NTS key exchange, cookies and authenticated NTP.
- James C. Corbett et al. "Spanner: Google's Globally-Distributed Database." *OSDI*, 2012. A clock that reads an interval containing actual time, and a wait until a time is certainly past.
- AWS ClockBound, <https://github.com/aws/clock-bound>. A daemon that publishes a clock's bound as an earliest and a latest time, the same shape as a reading.
