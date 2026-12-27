# Contributing

Thanks for helping with bounded-clock. This file says how to report a problem, propose a change, and what a pull request needs before it merges. Everyone taking part follows the [code of conduct](CODE_OF_CONDUCT.md).

## Reporting a bug or asking for a feature

Open a [GitHub issue](https://github.com/dzong-labs/bounded-clock/issues). For a bug, give the version or commit, the platform, the servers the clock was given, what you expected and what happened.

A question about using the clock, or an idea that isn't a concrete request yet, goes to [GitHub Discussions](https://github.com/dzong-labs/bounded-clock/discussions). Issues are for bugs and for work that is agreed or ready to agree on.

A security flaw goes through [SECURITY.md](SECURITY.md) instead, never a public issue.

## Proposing a change

For anything larger than a small fix, open an issue first so we can agree on the design before you write the code. A change to what a reading promises, or to the faults, starts in [the clock's spec](docs/specs/clock.md).

Then send a pull request against `main`. Each pull request is squashed into one commit, so its title becomes the commit message. Write it in the imperative and say what changes, as the existing history does: "Strip comments; let names and types carry the meaning".

## What a pull request needs

CI's `passed` check must succeed. It runs these, and the hooks run most of them locally:

- Formatting: `cargo fmt --all --check`.
- Lints: `cargo clippy --all-targets --all-features` with warnings denied. The crate denies `unsafe` outside the libc call that reads Linux's clocks, and denies `unwrap`, `expect`, `panic!`, indexing and their kin, tests included: failures are values, and tests return `Result` and propagate with `?`.
- Docs: `cargo doc --no-deps` with warnings denied.
- Tests: `cargo test`, in the dev and release profiles. They need IPv6 loopback (`::1`).
- Coverage: line coverage stays at or above 95%, measured with `cargo llvm-cov`.
- Mutation testing: no mutant of a line the pull request changes survives `cargo mutants`. The weekly workflow runs it on the whole crate.
- Dependency audit: `cargo audit --deny warnings`, and again with `--file fuzz/Cargo.lock`, since the fuzz crate keeps its own lockfile.
- Dependency graph: `cargo deny --locked check bans licenses sources`, under the rules in `deny.toml`.
- Fuzzing: every target under `fuzz/` for 30 seconds, with `scripts/fuzz.sh`.
- CodeQL, for Rust and for the workflows.
- Sign-off: every commit is signed off by its author, as [License](#license) describes. The `DCO` check verifies it on every pull request; only Dependabot's own commits, on pull requests it opened, are exempt.

Enable the hooks once per clone:

```sh
git config core.hooksPath .githooks
```

The prepare-commit-msg hook signs off each commit, and the commit-msg hook requires a `Fixes #N` line naming the issue the change implements, or `Fixes N/A` when there is none. The `Issue` check holds each pull request's description to the same rule. The pre-push hook needs `cargo-llvm-cov`, `cargo-audit` and `cargo-deny`. `OsTime`'s Linux code compiles only on Linux, and CI runs mutation testing there: `scripts/linux.sh` runs clippy, the tests or `cargo mutants` locally in podman. `scripts/linux.sh mutants` tests only the lines changed since the branch left `origin/main`, as CI does. Install cargo-mutants into the container's tools volume once with `scripts/linux.sh install --locked --root /tools cargo-mutants@27.1.0`. The build output goes with the container; only the toolchain, the cargo registry and the tools stay in named volumes.

## Proofs

The Lean proofs build as [proofs/README.md](proofs/README.md) says. Kani doesn't run on Windows, so `scripts/linux.sh` runs its harnesses in podman. Install Kani into the container's tools volume once, then run it:

```sh
scripts/linux.sh install --locked --root /tools kani-verifier@0.68.0
scripts/linux.sh kani setup
scripts/linux.sh kani
```

## Tests

Tests come with the change, written first where you can. New behaviour gets tests of that behaviour, and a bug fix gets a test that fails without the fix. [The clock's spec](docs/specs/clock.md#required-tests) lists the classes of test each clock requires, and a change keeps every class covered. A pull request that adds functionality without tests won't merge. A test is deterministic: it reads no real clock, never sleeps and doesn't depend on timing, but drives the clocks through `ManualTime` or scripted reads. [The spec](docs/specs/clock.md#required-tests) lists the tests that don't yet.

## Code

- No `unsafe` beyond the libc call that reads the kernel's clocks. A new one needs a reason in the pull request, and a `SAFETY` comment that says why it holds.
- A reading's time comes from the injected `TimeSource`, never `SystemTime` directly, so tests can step, pause and drift the clocks with `ManualTime`.
- A clock faults rather than give a reading that may miss actual time.
- Cryptography goes through the existing libraries: `rustls` for TLS, `aes-siv` for NTS's authentication, and `getrandom` for random bytes. Don't implement a primitive.
- A new dependency needs a reason in the pull request. Prefer well-maintained crates with few dependencies of their own.
- A change a user can see updates the [README](README.md) and the spec. Its pull request title becomes its line in the release notes on [GitHub Releases](https://github.com/dzong-labs/bounded-clock/releases), so write the title for a user.

## License

bounded-clock is licensed under [Apache-2.0](LICENSE). By sending a pull request you agree that your contribution is licensed under the same terms, as section 5 of the license says.

Each commit must be signed off under the [Developer Certificate of Origin](https://developercertificate.org): a `Signed-off-by` line with your name and email certifies that you have the right to submit the change under the project's license. `git commit -s` adds the line, and so does the prepare-commit-msg hook in `.githooks`. A commit without it fails the `DCO` check.
