# Changelog

Each release lists what changed for people who build on bounded-clock. Security fixes are listed first in their release, with the advisory and CVE. bounded-clock follows [Semantic Versioning](https://semver.org); before 1.0, a minor release can break the API.

## Unreleased

### Added

- `CrossCheckClock`, on Linux, and `Mode::CrossCheck(servers)`, which builds it: the Linux kernel's clock checked at each reading against NTP. When the two readings don't overlap, the kernel's is widened over NTP's until chrony has measured after it, and NTP's is served; otherwise the narrower is. A step that still overlaps NTP's reading goes unseen, and a reading can then miss by up to twice NTP's bound. Where chrony can't be read or the kernel isn't synchronized at construction, and off Linux, the mode gives an `NtpClock` for the life of the process: nothing is checked, `ClockStatus.unchecked` stays `None`, and only the `SystemClock` variant shows it. Breaking: on Linux `SystemClock` gains the variant `CrossCheck`, so a `match` on it needs the new arm. Breaking: `ClockStatus` gains `unchecked`, which says when a `CrossCheckClock` serves one side's reading because the other faulted, so code that builds or destructures a `ClockStatus` needs the new field.
- `Servers::answering_within`, behind `test-util`, sets each query's deadline, 1 s by default. The integration tests wait 4 s, so a loaded machine no longer fails them.

### Changed

- Breaking: the constructors of `NtpClock`, `LinuxClock` and `SystemClock` are renamed to `prime`, which the new `CrossCheckClock` uses too. `NtpClock::sync` is `NtpClock::prime` and `NtpClock::sync_with` is `NtpClock::prime_with`; `LinuxClock::detect` is `LinuxClock::prime` and `LinuxClock::detect_with` is `LinuxClock::prime_with`; `SystemClock::detect` is `SystemClock::prime`. The old names are gone. Only `SystemClock`'s parameter changes, as below.
- `refresher` times each refresh from the end of the one before, not from when it was due, so a period is the clock's `refresh_interval` and the time the refresh took, slightly longer than before: for an `NtpClock`, 64 s and the sync. While a step is held, two reads of chrony together must take under about 1 s, or the release waits.
- Breaking: `ClockFault` gains `Regressed { by }` and `FaultCounts` gains `regressed`. `LinuxClock` and `NtpClock` never give an `earliest` below one they've given: a reading that ends short of it faults `Regressed`, and the clock stays faulted until its own `earliest` has caught up. The exception is that `NtpClock` starts over after an inserted leap second, which Unix time repeats. A `match` on `ClockFault` needs the new arm. Readings can be narrower than before, since `earliest` is raised and `latest` isn't.
- Breaking: `TimeSource` requires a new method, `unslewed`, a clock that counts time suspended at a rate no time service adjusts, and `Moment` gains the field `unslewed`. A source of your own must say which clock that is; returning the monotonic clock is wrong where a time service slews it. `ManualTime` gains `advance_slewed`. A reading takes a few more clock reads.
- `NtpClock`'s bounds are wider on a host where chrony or another service corrects the oscillator's frequency: its samples now age on the oscillator as the kernel calibrated it, so the measured drift allowance includes the error chrony would otherwise remove. A host whose raw clock is off by more than 500 ppm, as some virtual machines' may be, is outside what the clock assumes.
- Breaking: `SystemClock::prime` takes a `Mode` in place of `Servers`. `Mode::Chrony { fallback: Some(servers) }` takes NTP from those servers when chrony can't be read or the kernel isn't synchronized, as `SystemClock::detect(servers)` did in 0.1.0; `Mode::Chrony { fallback: None }` never opens the network and returns the error instead. `LinuxClock::prime` and `prime_with` return `Result<_, ClockError>` in place of `Option`, and fail with the new `ClockError::Chrony` when chrony's command port doesn't answer. `SystemClock::refresh` on the Linux clock reads chrony. `ClockStatus` gains `carried`, the step the Linux clock carries, and `chrony_unreachable`, how long chrony hasn't answered.
- `NtpClock` keeps the interval from the lowest to the highest point a majority of servers cover, rather than the overlap of the largest clique. A reading holds actual time whenever most servers are honest, even when a liar's range overlaps theirs, at the cost of a wider bound when servers only partly overlap. A server is a falseticker when its range holds no point a majority covers.
- NTS key exchange uses aws-lc-rs as rustls's crypto provider, in place of ring, which rustls 0.23.48 deprecates. Building it needs a C compiler, and on some targets cmake. The provider is chosen with the `aws-lc-rs` feature, the default, or the `ring` feature, so an app can match the provider its own rustls uses; rustls with both compiled in and no process default panics in `ClientConfig::builder()`.

### Fixed

- `LinuxClock` and `CrossCheckClock` took the `maxerror` of a kernel kept by systemd-timesyncd or ntpd as chrony's, when something still answered as chrony. timesyncd writes a `maxerror` of 0, so a reading could miss actual time by the whole offset being slewed, without a fault ([#66](https://github.com/dzong-labs/bounded-clock/issues/66)). A kernel with its PLL on, which chrony turns off, now faults `Unsynchronized`, and `prime` fails on it. After a step by timesyncd, which leaves the PLL off, a clock built before its next adjustment can still miss ([#93](https://github.com/dzong-labs/bounded-clock/issues/93)).
- `LinuxClock` and `CrossCheckClock` took the kernel's `maxerror` as the bound of a system clock read after it, so a process paused between the two, while chrony wrote a new bound and slewed, could give a reading that missed actual time without a fault ([#84](https://github.com/dzong-labs/bounded-clock/issues/84)). A reading now widens by an eighth of the monotonic time between them, so one paused there for about 8 s or more faults `Unsynchronized`. chrony itself starts a slew just before it writes the new `maxerror`, and a reading between those two can still miss ([#89](https://github.com/dzong-labs/bounded-clock/issues/89)).
- `LinuxClock` lost the part of a step of the system clock that hid within the uncertainty of the moments it was measured between: a step within it was never carried, and a larger one was carried short, so later readings could miss actual time without a fault ([#62](https://github.com/dzong-labs/bounded-clock/issues/62)). The clock now compares each reading with a reference moment rather than the reading before, carries all a step can be, and widens each reading by what could still hide. A `TimeSource` of your own used by a `LinuxClock` must now have its monotonic clock slewed with its system clock: any drift between them builds up and is carried as a step. A `moment` it overrides must have the system clock read within half of `uncertainty` of `monotonic`. A step that chrony measures and another step undoes, both unseen by any reading, can still be missed.
- A later reading of one clock could have a lower `earliest` than an earlier one, so a moment a wait had resolved on could read as not yet passed ([#65](https://github.com/dzong-labs/bounded-clock/issues/65)). On a healthy Linux host this happened once a second, as the kernel grew its error bound by 500 µs, and also on a step of the system clock, and on a resync that dropped a sample or raised the drift allowance.
- `NtpClock` aged its samples on `CLOCK_BOOTTIME`, which chrony slews along with the system clock, by up to 83,333 ppm at its default and far past the 500 ppm the bound allows, so while chrony corrected an offset a reading could miss actual time by nearly the whole correction without a fault: 89 ms of a 100 ms one ([#60](https://github.com/dzong-labs/bounded-clock/issues/60)). Samples now age, and drift is measured, on `CLOCK_MONOTONIC_RAW` plus the time suspended.
- `NtpClock` capped its measured drift allowance at the 500 ppm limit, so a clock measured past it, as at 800 ppm, was read as if within it and could miss actual time without a fault. It now faults `Drifted` while the whole measured range is past the limit, on reads and resyncs, and keeps the window's samples instead of restarting from the new one. A resync that disagrees with a window of one sample, or a pause the clocks miss between syncs, can now fault reads until a later sync, where before the clock read from the fresh sample.
- `LinuxClock` stopped carrying a step of the system clock at the second drop of the kernel's bound, but chrony rewrites the bound on packets before it has measured a step, so after a step something other than chrony made, readings could miss actual time by nearly the whole step without a fault ([#59](https://github.com/dzong-labs/bounded-clock/issues/59)). The clock now holds a step until chrony's own reports, read over its command port on localhost, show that every sample of every source that has any, offline ones too, was taken after it and chrony has updated since, read every second while a step is carried. Releasing needs the refresher running, and a step chrony makes itself is carried for as long as its regressions keep samples from before it, so operators limit `makestep` to startup. A source that answered before a step and then went offline holds it until it answers again or is removed. A process that starts after a step chrony hasn't yet measured still can't know of it, a known limitation A12 states.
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
