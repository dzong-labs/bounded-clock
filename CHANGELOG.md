# Changelog

Each release lists what changed for people who build on bounded-clock. Security fixes are listed first in their release, with the advisory and CVE. bounded-clock follows [Semantic Versioning](https://semver.org); before 1.0, a minor release can break the API.

## Unreleased

### Added

- `Servers::answering_within`, behind `test-util`, sets each query's deadline, 1 s by default. The integration tests wait 4 s, so a loaded machine no longer fails them.

### Changed

- Breaking: `SystemClock::detect` takes a `Mode` in place of `Servers`. `Mode::Chrony { fallback: Some(servers) }` takes NTP from those servers when chrony can't be read or the kernel isn't synchronized, as `detect(servers)` did; `Mode::Chrony { fallback: None }` never opens the network and returns the error instead. `LinuxClock::detect` and `detect_with` return `Result<_, ClockError>` in place of `Option`, and fail with the new `ClockError::Chrony` when chrony's command port doesn't answer. `SystemClock::refresh` on the Linux clock reads chrony. `ClockStatus` gains `carried`, the step the Linux clock carries, and `chrony_unreachable`, how long chrony hasn't answered.
- `NtpClock` keeps the interval from the lowest to the highest point a majority of servers cover, rather than the overlap of the largest clique. A reading holds actual time whenever most servers are honest, even when a liar's range overlaps theirs, at the cost of a wider bound when servers only partly overlap. A server is a falseticker when its range holds no point a majority covers.
- NTS key exchange uses aws-lc-rs as rustls's crypto provider, in place of ring, which rustls 0.23.48 deprecates. Building it needs a C compiler, and on some targets cmake. The provider is chosen with the `aws-lc-rs` feature, the default, or the `ring` feature, so an app can match the provider its own rustls uses; rustls with both compiled in and no process default panics in `ClientConfig::builder()`.

### Fixed

- `LinuxClock` stopped carrying a step of the system clock at the second drop of the kernel's bound, but chrony rewrites the bound on packets before it has measured a step, so after a step something other than chrony made, readings could miss actual time by nearly the whole step without a fault ([#59](https://github.com/dzong-labs/bounded-clock/issues/59)). The clock now holds a step until chrony's own reports, read over its command port on localhost, show that every sample of every source chrony could combine was taken after it and chrony has updated since, read every second while a step is carried. Releasing needs the refresher running, and a step chrony makes itself is carried for as long as its regressions keep samples from before it, so operators limit `makestep` to startup. A process that starts after a step chrony hasn't yet measured still can't know of it, a known limitation A12 states.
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
