# Changelog

Each release lists what changed for people who build on bounded-clock. Security fixes are listed first in their release, with the advisory and CVE. bounded-clock follows [Semantic Versioning](https://semver.org); before 1.0, a minor release can break the API.

## Unreleased

### Added

- `Servers::answering_within`, behind `test-util`, sets each query's deadline, 1 s by default.
- `Servers::on_network`, with `Network`, `Arrival` and `Peer`, behind `test-util`: a test scripts each server's replies, delays and losses, so a sync opens no socket and waits no real time.

### Changed

- Breaking: `Clock::wait` takes the `Reading` it waits out, not a `Nanos`, and resolves once `earliest` is past its `latest`: replace `clock.wait(reading.latest)` with `clock.wait(reading)`. To wait past another writer's stamp, build a `Reading` whose `latest` is the stamp. A `Clock` of your own changes its signature too.
- Breaking: `NtpClock::sync` is renamed `NtpClock::prime` and `NtpClock::sync_with` is `NtpClock::prime_with`. The old names are gone.
- `refresher` times each refresh from the end of the one before, not from when it was due, so a period is 64 s and the time the refresh took, slightly longer than before.
- Breaking: `ClockFault` gains `Regressed { by }` and `FaultCounts` gains `regressed`. `NtpClock` never gives an `earliest` below one it has given: a reading that ends short of it faults `Regressed`, and the clock stays faulted until its own `earliest` has caught up. A `match` on `ClockFault` needs the new arm. Readings can be narrower than before, since `earliest` is raised and `latest` isn't.
- Breaking: `TimeSource` requires a new method, `unslewed`, a clock that counts time suspended at a rate no time service adjusts, and `Moment` gains the field `unslewed`. A source of your own must say which clock that is; returning the monotonic clock is wrong where a time service slews it. `ManualTime` gains `advance_slewed`. A reading takes a few more clock reads.
- Breaking: `TimeSource` requires a new method, `awake`, which counts what `monotonic` does less the time suspended, and `Moment` gains the fields `suspended_at_most` and `suspended_at_least`. A source of your own must say which clock that is: returning the monotonic clock, where the platform can tell the two apart, hides every suspend. `ManualTime` gains `suspend`. After a suspend, an `NtpClock` now faults `Unsynchronized` until it has measured again, a wait in progress ends with that fault if it reads before the clock has measured again, and one being built while a suspend falls fails.
- `NtpClock`'s bounds are wider on a host where chrony or another service corrects the oscillator's frequency: its samples now age on the oscillator as the kernel calibrated it, so the measured drift allowance includes the error chrony would otherwise remove. A host whose raw clock is off by more than 500 ppm, as some virtual machines' may be, is outside what the clock assumes.
- `NtpClock` keeps the interval from the lowest to the highest point a majority of servers cover, rather than the overlap of the largest clique. A reading holds actual time whenever most servers are honest, even when a liar's range overlaps theirs, at the cost of a wider bound when servers only partly overlap. A server is a falseticker when its range holds no point a majority covers.
- NTS key exchange uses aws-lc-rs as rustls's crypto provider, in place of ring, which rustls 0.23.48 deprecates. Building it needs a C compiler, and on some targets cmake. The provider is chosen with the `aws-lc-rs` feature, the default, or the `ring` feature, so an app can match the provider its own rustls uses; rustls with both compiled in and no process default panics in `ClientConfig::builder()`.

### Removed

- Breaking: `LinuxClock`, the kernel's error bound read through `adjtimex`, and `SystemClock`, which chose between it and `NtpClock`, are gone. `NtpClock` is the one clock that reads actual time: replace `SystemClock::detect(servers)` with `NtpClock::prime(servers)`, and give it servers on Linux too.

### Fixed

- A `TimeSource` shared as an `Arc` lost its own `moment` to the default, so an `NtpClock` given one didn't use the uncertainty or time suspended the source reported ([#105](https://github.com/dzong-labs/bounded-clock/issues/105)).
- A sync that cleared one leap second wasn't checked against a later one it announced, so one that may have spanned that month's last second stored its sample ([#108](https://github.com/dzong-labs/bounded-clock/issues/108)). It now fails with `ClockError::Fault(ClockFault::Unsynchronized)` and takes no sample, and the clock keeps the earlier leap noted until a sync that can.
- A pause that the monotonic clocks miss, before a server stamped its reply, could make a sync look begun after a leap second it was begun before, when a slow clock read let the pause through the jump check ([#109](https://github.com/dzong-labs/bounded-clock/issues/109)). A sync now takes what the jump check widens by, and the unslewed clock's drift, off the time it may have begun. No wrong reading was shown: the sample was wide enough to fault.
- A sync whose replies were stamped before a leap second and whose sample was stored after it, as when one server doesn't answer within its timeout, took the replies as past the leap. It cleared the leap and served readings a second off, so a wait could resolve early, and a clock built by such a sync noted no leap ([#102](https://github.com/dzong-labs/bounded-clock/issues/102)). A leap is now past only for a sync certain to have begun after it. A sync that may span a leap, or fall in the month's last second before it, fails with `ClockError::Fault(ClockFault::Unsynchronized)` and takes no sample, `NtpClock::prime` included.
- A sync whose time fell in the last month a `u64` of nanoseconds reaches, in the year 2554, overflowed ([#103](https://github.com/dzong-labs/bounded-clock/issues/103)).
- A pause that the monotonic clocks miss, falling during a sync after a server had stamped its reply, was taken out of the sample's offset, so readings could run behind actual time by the pause, less the bound, without a fault, even where the system clock counted it ([#99](https://github.com/dzong-labs/bounded-clock/issues/99)). A sync now compares the system clock with the monotonic clock from each request to the moment it stores the sample, as a reading does: the sample is widened by the difference, or past 10 ms the sync fails with `ClockError::Fault(ClockFault::Jumped)`. A step of the system clock during a sync, which before cost nothing, now costs the same width or a failed sync. A sync that fails with a fault now counts it in `ClockStatus::faults` as well as in `failed_syncs`.
- After a suspend, `NtpClock` read on as if the kernel had counted the time slept exactly. It estimates it, from an RTC that can be read in whole seconds or have drifted, and adds the estimate to the system clock and the monotonic clock alike, so a reading could miss actual time by the estimate's error, over a second after a long sleep, without a fault ([#61](https://github.com/dzong-labs/bounded-clock/issues/61)). No sample is now read across a suspend. A sleep the kernel adds nothing for still goes unseen.
- A later reading of one clock could have a lower `earliest` than an earlier one, so a moment a wait had resolved on could read as not yet passed ([#65](https://github.com/dzong-labs/bounded-clock/issues/65)). This happened on a step of the system clock, and on a resync that dropped a sample or raised the drift allowance.
- `NtpClock` aged its samples on `CLOCK_BOOTTIME`, which chrony slews along with the system clock, by up to 83,333 ppm at its default and far past the 500 ppm the bound allows, so while chrony corrected an offset a reading could miss actual time by nearly the whole correction without a fault: 89 ms of a 100 ms one ([#60](https://github.com/dzong-labs/bounded-clock/issues/60)). Samples now age, and drift is measured, on `CLOCK_MONOTONIC_RAW` plus the time suspended.
- `NtpClock` capped its measured drift allowance at the 500 ppm limit, so a clock measured past it, as at 800 ppm, was read as if within it and could miss actual time without a fault. It now faults `Drifted` while the whole measured range is past the limit, on reads and resyncs, and keeps the window's samples instead of restarting from the new one. A resync that disagrees with a window of one sample, or a pause the clocks miss between syncs, can now fault reads until a later sync, where before the clock read from the fresh sample.
- `NtpClock` grew its bounds by 500 ppm of monotonic time, but the drift limit is 500 ppm of actual time, and a monotonic clock running that slow counts less time than passed. On such a clock a bound fell short by 0.25 ppm of the time since its sample, 16 µs over a 64 s poll, so a reading could miss actual time. Bounds now grow by 500.251 ppm of monotonic time, rounded up, which the unmeasured drift allowance in `ClockStatus` reports as 500,251 ppb.
- An NTP answer's bound could miss the actual offset by a few nanoseconds, because the round trip's half, the root distance and the server's timestamps all rounded down. The bound now rounds up, with 1 ns for the timestamps' lost fractions.
- An NTP answer's bound left out the server's precision, how finely its clock reads, which RFC 5905 §8 counts. The bound now adds it. A reply claiming a precision coarser than 2^−6 s is refused, including the 0 some SNTP servers send in place of a real precision.

## 0.1.0

The first release.

### Added

- The `Clock` port: `now()` gives a `Reading { earliest, latest }` in nanoseconds since the Unix epoch, and `wait(until)` resolves once actual time is certainly past `until`.
- Faults instead of wrong readings: `Jumped`, `Drifted` and `Unsynchronized`.
- `NtpClock`: NTP servers asked in parallel, the majority's range kept, a window of eight samples, and a drift allowance measured from the window.
- NTS, RFC 8915: key exchange over TLS 1.3, against Mozilla's roots or a private root, and authenticated queries with AES-SIV.
- Kiss-o'-Death handling, with limits on what an unauthenticated kiss can do.
- `LinuxClock`: the kernel's `maxerror`, read through `adjtimex`, with steps the kernel's bound doesn't cover added to it.
- `SystemClock`: the Linux kernel's clock where it reports a bound, and NTP everywhere else.
- `DevClock`, and `ManualClock` and `ManualTime` behind the `test-util` feature.
- `refresher`, which resyncs every 64 seconds, and `ClockStatus` for metrics.

### Security and testing

- A [threat model](docs/notes/threat-model.md) and an [assurance case](docs/notes/assurance-case.md).
- Panics and unchecked indexing denied by lint, tests included, and `unsafe` limited to the libc calls that read the kernel's clock.
- Four fuzz targets for the NTP and NTS parsers, and property tests of the clock's arithmetic and the servers' agreement.
- Mutation testing, a 95% line-coverage floor, cargo audit and cargo-deny on every pull request.
- An [OpenSSF Scorecard](https://scorecard.dev/viewer/?uri=github.com/dzong-labs/bounded-clock) score for the repository.

## Later releases

Release notes after 0.1.0 are published with each [GitHub release](https://github.com/dzong-labs/bounded-clock/releases), not in this file.
