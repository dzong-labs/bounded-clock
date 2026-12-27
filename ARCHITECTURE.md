# Architecture

bounded-clock is one Rust library crate. A service links it, picks a clock, and reads time as a range that contains actual time. The [README](README.md) introduces the clocks, [the clock's spec](docs/specs/clock.md) says what each promises and how, and the [threat model](docs/notes/threat-model.md) says what each input may control.

## The port

`Clock` is the one interface a caller depends on: `now()` gives a `Reading { earliest, latest }` or a `ClockFault`, and `wait(reading)` resolves once actual time is certainly past `reading.latest`. Every clock implements it, so a service can run on `NtpClock` in production and on `DevClock` or `ManualClock` in its own tests.

## Clocks and where their bounds come from

- `NtpClock` measures its own bound. It asks NTP servers directly, over NTS where they offer it, keeps the interval from the lowest to the highest point a majority of them cover, and holds the last eight samples in a window whose bounds grow by the drift it measures between syncs.
- `DevClock` and `ManualClock` are test clocks, the second behind the `test-util` feature.

## Time sources

A clock reads the system clock, a monotonic clock, an unslewed clock and an awake clock through a `TimeSource`. Samples age, and drift is measured, on the unslewed clock; the monotonic clock is slewed along with the system clock, so comparing those two finds a step without taking a slew for one. The monotonic clock less the awake one is the time suspended, and no sample is read across a change in it. `OsTime` reads the operating system's, as [the spec](docs/specs/clock.md#time-sources) says. `ManualTime`, behind `test-util`, lets a test pass time, slew, step the system clock, or pause it, so the tests drive `NtpClock` through steps, suspends and drift without waiting on real time.

## Modules

- `clock`: the port, `Reading`, `Nanos` and `ClockFault`.
- `time`: `TimeSource`, `OsTime`, `ManualTime` and `Moment`, an unslewed and then a system clock reading, taken between two monotonic ones.
- `wall`: the sampled window, its drift measure, the floor that keeps `earliest` from stepping back, and `NtpClock`'s `wait`.
- `ntp`: `NtpClock` and a sync across its servers.
  - `ntp::packet`: the NTP packet, and an answer's offset and bound.
  - `ntp::exchange`: asking a server's addresses in turn, plain or over NTS.
  - `ntp::select`: the interval a majority of servers cover, and the falsetickers.
  - `ntp::schedule`: polling and Kiss-o'-Death holds.
  - `ntp::leap`: the month's end and the last-day rule for leap seconds, and the span of a sync a leap is judged by.
- `nts`: NTS key exchange over TLS 1.3, cookies, and the authenticated extension fields of a query and its reply.
- `servers`: the server list, its trust roots, and name lookups.
- `net`: a query's sockets and the clock its deadlines run on, and under `test-util` the network a test scripts in their place.
- `refresher` and `status`: the background resync, and the status a service exports as metrics.
- `dev` and `manual`: the test clocks.

## Threads and blocking

`now()` never touches the network: it reads the window under a short lock. A sync blocks, so a caller runs it off the async runtime. `refresher` does that with Tokio's `spawn_blocking`, 64 seconds after the last refresh ended, and reports each result to a callback.

A sync asks every server at once, each on a scoped thread of its own, and every query has a 1 s deadline. Name lookups run on threads of their own, since a system lookup can't be interrupted, at most three for a name. A thread that panics fails only its own query, as `ClockError::Panicked`.

## Design decisions

- **Refuse rather than guess.** A clock that can't bound actual time faults, and a caller can't stamp until it recovers.
- **`earliest` never steps back.** `NtpClock` keeps the highest `earliest` it has given, under the lock its readings are taken under, and faults rather than give a reading that ends before it.
- **Bounds that grow.** Between samples a bound grows by the measured drift, or when the window can't measure it by 500 ppm of actual time, 500.251 ppm of the unslewed time that passed, so an old sample loosens rather than goes wrong.
- **Agreement over trust.** A sync needs three answers, keeps the interval from the lowest to the highest point a majority covers, and drops the servers whose range holds no such point.
- **Authenticated time.** `Servers::nts` checks each key exchange server against Mozilla's roots, or a private root with `trusting_only`, and the clock refuses a reply that doesn't verify. A production server list is all NTS.
- **No panics.** Failures are values, `unsafe` is limited to the libc call that reads the kernel's clocks, and lints deny `unwrap`, `expect`, `panic!` and indexing, tests included.
- **Injected time.** Every reading comes from a `TimeSource`, so the tests control time.
- **The system clock is never set.** The crate reads time; a time service sets it.
