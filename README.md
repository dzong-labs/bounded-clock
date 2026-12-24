# bounded-clock

[![OpenSSF Scorecard](https://api.scorecard.dev/projects/github.com/dzong-labs/bounded-clock/badge)](https://scorecard.dev/viewer/?uri=github.com/dzong-labs/bounded-clock)

A clock whose readings bound actual time. `now()` returns a `Reading { earliest, latest }` in nanoseconds since the Unix epoch: actual time is at or past `earliest` and not past `latest`. `wait(until)` resolves once the clock's `earliest` time is past `until`, so actual time is certainly past it.

```rust
let reading = clock.now()?;      // a ClockFault when the clock can't be trusted
stamp(reading.latest);           // no clock that reads actual time has passed this yet
clock.wait(reading.latest).await?;
// Any reading taken from now on, on any machine whose clock reads actual time,
// has a later `latest`.
```

## Clocks

- `SystemClock` is the production clock: the Linux kernel's own bound where chrony keeps one, checked against NTP if the configuration asks, and NTP where it doesn't and the configuration names servers.
- `CrossCheckClock` reads `LinuxClock` and `NtpClock` together. When their readings don't overlap it widens the kernel's over NTP's and serves NTP's, which catches a step chrony hasn't measured, even one made before the process started, if it is large enough to separate them ([E50](docs/assume-guarantee.md) is what it doesn't catch). If chrony can't be read or the kernel isn't synchronized when it is built, `SystemClock` runs on NTP alone for the life of the process: `ClockStatus.unchecked` stays `None`, and only the variant, `SystemClock::Ntp`, shows it.
- `LinuxClock` reads the kernel's `maxerror` through `adjtimex`, and catches steps the kernel's bound doesn't cover. It holds each until chrony, asked over its command port on localhost, has measured after it. Only `refresh` asks, so releasing a step needs `refresher` running, which refreshes every second while a step is held, or a caller refreshing as `refresh_interval` says.
- `NtpClock` asks NTP servers directly, over NTS where they offer it, keeps the interval from the lowest to the highest point a majority of them cover, and grows the bound by the drift it measures between syncs, on a clock no time service slews.
- `DevClock` is a counter for a single process, and `ManualClock`, behind the `test-util` feature, is set by hand.

Production runs on Linux 3.2 or later, the oldest kernel Rust's standard library supports. Other platforms are for development, where `SystemClock` is an `NtpClock`.

## Quick start

The crate isn't on crates.io. Depend on a release's tag through Git:

```toml
[dependencies]
bounded-clock = { git = "https://github.com/dzong-labs/bounded-clock", tag = "v0.1.0" }
```

The operator chooses whether the clock may reach NTP servers. `SystemClock::detect` takes a `Mode`:

```rust
// chrony's bound, checked at each reading against these servers
let clock = SystemClock::detect(Mode::CrossCheck(servers))?;
// chrony, or NTP from these servers when chrony can't be read
let clock = SystemClock::detect(Mode::Chrony { fallback: Some(servers) })?;
// chrony only, no network: an error when chrony can't be read
let clock = SystemClock::detect(Mode::Chrony { fallback: None })?;
```

Or clone the repository and run the example, which takes the production clock, `SystemClock`, in cross-check mode against four public NTS servers, and prints a reading and the clock's status every five seconds:

```sh
git clone https://github.com/dzong-labs/bounded-clock && cd bounded-clock
cargo run --example watch
```

NTS needs outbound UDP 123 and TCP 4460. `cargo run --example watch -- <host>...` names other NTS servers; a sync needs three that answer.

NTS uses rustls with aws-lc-rs as its crypto provider, which needs a C compiler to build. An app whose rustls uses ring adds `default-features = false, features = ["ring"]` to the dependency, so only one provider is compiled in. Without `default-features = false`, both providers are compiled in: bounded-clock uses aws-lc-rs, and the app's own `ClientConfig::builder()` panics unless it installs a default provider. With neither feature, the crate doesn't build.

## Docs

- [The clock](docs/specs/clock.md): the port, the faults, NTP and NTS, the clocks and the tests each requires.
- [Clock work left](docs/notes/clock-work-left.md): what is deferred, and what was tried and rejected.
- [Architecture](ARCHITECTURE.md): the modules, the threads, and the design decisions.
- [Roadmap](ROADMAP.md): what comes next, and what is not planned.

## Development

`cargo test` runs the tests. `rust-toolchain.toml` installs the stable toolchain with clippy, rustfmt and rust-analyzer. Line coverage stays at or above 95%, measured with `cargo llvm-cov`.

Enable the hooks once per clone. Before each commit they check formatting, lints, docs and tests; before each push, coverage, the dependency audit and `cargo deny`, as CI does. The push checks need `cargo-llvm-cov`, `cargo-audit` and `cargo-deny`. The prepare-commit-msg hook signs off each commit, as [CONTRIBUTING.md](CONTRIBUTING.md) requires.

```sh
git config core.hooksPath .githooks
```

`deny.toml` allows crates only from crates.io and under permissive licenses, and bans wildcard versions and OpenSSL. The crate's lints deny `unsafe` outside the two libc calls the Linux clock needs, and deny `unwrap`, `expect`, `panic!` and indexing, tests included.

`scripts/linux.sh` runs any cargo command for the Linux target in a podman container, so the Linux-only code compiles, tests and mutates on Windows. Mutation testing runs in CI on each pull request, on the lines it changes, and `scripts/linux.sh mutants` runs it locally on the lines the branch changes.

Five fuzz targets under `fuzz/` cover the parsers that read hostile input: the NTP reply, the NTS key exchange response, NTP extension fields, NTS reply verification, and chrony's command replies. Each pull request fuzzes every target for 30 seconds, and the weekly workflow fuzzes each for ten minutes, runs the property tests with 100,000 cases, and checks that the release package is reproducible: `scripts/reproducible.sh` packages the crate twice, from two clones, and compares them bit for bit. It also measures branch coverage, which needs a nightly toolchain, and shows it in the run's summary. Locally, on Linux, with a nightly toolchain and `cargo-fuzz`:

```sh
NIGHTLY=nightly-2026-10-01 scripts/fuzz.sh 60
```

[CONTRIBUTING.md](CONTRIBUTING.md) says how to propose a change and what a pull request needs. [GOVERNANCE.md](GOVERNANCE.md) says how decisions are made, who holds which role, and how the project continues without its maintainer. [ACCESSIBILITY.md](ACCESSIBILITY.md) says what bounded-clock commits to for people using assistive technology, and how to report a barrier. Release notes are on [GitHub Releases](https://github.com/dzong-labs/bounded-clock/releases), and in [CHANGELOG.md](CHANGELOG.md) for 0.1.0.

## Upgrading

Before 1.0, a minor release can break the API; only the latest release gets fixes. Each release's notes on [GitHub Releases](https://github.com/dzong-labs/bounded-clock/releases) list what changed and how to move code across. To upgrade:

1. Read the release notes for every release you skip.
2. Change the tag in your `Cargo.toml` and run `cargo update -p bounded-clock`.
3. Build and run your tests. A change to the API fails the build; a change to what a reading or a fault means is in the release notes, and in [the clock's spec](docs/specs/clock.md).

## Security

Report a vulnerability privately, as [SECURITY.md](SECURITY.md) describes, never in a public issue. SECURITY.md also says how to verify a release's signed package.

The [threat model](docs/notes/threat-model.md) names what each input to the clock may control, and the [assurance case](docs/notes/assurance-case.md) argues, with evidence, that the clock's security requirements hold.

## License

[Apache 2.0](LICENSE).
