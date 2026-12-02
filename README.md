# bounded-clock

A clock whose readings bound true time. `now()` returns a `Reading { earliest, latest }` in nanoseconds since the Unix epoch: true time is certainly past `earliest` and not yet past `latest`. `wait(until)` resolves once the clock's `earliest` time is past `until`, so true time is certainly past it.

```rust
let reading = clock.now()?;      // a ClockFault when the clock can't be trusted
stamp(reading.latest);           // no clock that reads true time has passed this yet
clock.wait(reading.latest).await?;
// Any reading taken from now on, on any machine whose clock reads true time,
// has a later `latest`.
```

## Clocks

- `SystemClock` is the production clock: the Linux kernel's own bound where chrony keeps one, and NTP everywhere else, Windows included.
- `LinuxClock` reads the kernel's `maxerror` through `adjtimex`, and catches steps the kernel's bound doesn't cover.
- `NtpClock` asks NTP servers directly, over NTS where they offer it, keeps the range where most of them agree, and grows the bound by the drift it measures between syncs.
- `DevClock` is a counter for a single process, and `ManualClock`, behind the `test-util` feature, is set by hand.

## Docs

- [The clock](docs/specs/clock.md): the port, the faults, NTP and NTS, the clocks and the tests each requires.
- [Clock work left](docs/notes/clock-work-left.md): what is deferred, and what was tried and rejected.

## Development

Enable the hooks once per clone, which run the CI checks before a commit and a push:

```sh
git config core.hooksPath .githooks
```

`scripts/linux.sh` runs any cargo command for the Linux target in a podman container, so the Linux-only code compiles, tests and mutates on Windows.

## License

[Apache 2.0](LICENSE).
