# Roadmap

What bounded-clock has built and what comes next. The open items are the plan for the next year, in order of priority. Done means built, tested above the 95% line-coverage floor, and merged. Until something is merged it stays on the list. [Clock work left](docs/notes/clock-work-left.md) keeps the detail behind each item, and the [threat model](docs/notes/threat-model.md) names what each input to the clock may control. The [proofs roadmap](docs/notes/proofs-roadmap.md) tracks the Lean proofs under `proofs/`.

1. The clock: the port, `NtpClock` with NTS, `LinuxClock`, `SystemClock`, the test clocks and the refresher, as [the clock's spec](docs/specs/clock.md) describes (done).
2. Clock platforms: run the `Clock platforms` workflow once by hand, `LinuxClock` under chrony and NTS from the public servers, so it then runs weekly.
3. Contention: measure `LinuxClock::now` at 32 threads with `cargo bench` on Linux. It reads the kernel under a lock, and the cost under contention hasn't been measured.
4. Container platforms: find out whether a container's kernel, as on ECS on Fargate, reports a synchronized clock, and whether a container can reach Amazon Time Sync at `169.254.169.123`.
5. A ClockBound clock: a `SystemClock` variant that reads AWS ClockBound's shared memory behind an opt-in feature, for a bound of microseconds. It needs a host that runs the ClockBound daemon.
6. A soak test: a long run that compares readings against a reference clock, such as ClockBound or a PTP hardware clock, and counts readings whose range misses it. It needs a host with a reference clock.
7. AES-128-GCM-SIV for NTS: offer AEAD 30 as a second choice after the required AES-SIV-CMAC-256. It waits until a server we use prefers AEAD 30.

## Not planned

bounded-clock will not do these, this year or later:

- Set the system clock. The crate reads time and bounds it; chrony or another time service sets it.
- Give a reading it can't bound. A clock faults instead, and a caller waits for it to recover.
- Replace `nts.rs` with ntp-proto, the protocol crate under ntpd-rs. Its NTS types aren't a public interface, and its key exchange can't trust a private root alone. [Clock work left](docs/notes/clock-work-left.md#explored-and-rejected) gives the detail.
