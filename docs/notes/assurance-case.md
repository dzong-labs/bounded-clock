---
title: The clock meets its security requirements because each is designed in and checked by tests and CI
type: note
summary: The clock's security requirements, the threat model and trust boundaries they rest on, and the secure design and countermeasures to common weaknesses that make each hold, with the evidence for each.
status: evolving
created: 2026-12-02
---

# The clock meets its security requirements because each is designed in and checked by tests and CI

The clock's assurance case sets out what bounded-clock guarantees, the threats it guards against, and the evidence that each guarantee holds.

## Security requirements

1. A reading contains actual time, or the clock faults instead, as long as the host's clocks are sound and most of the answering servers tell the truth.
2. An attacker on the network path can widen a reading or stop syncs, but over NTS can't move a reading off actual time.
3. An NTS reply that doesn't verify under the association's key is never used, and an unauthenticated packet can't end an association or hold a server for more than 1024 s.
4. A key exchange server is accepted only with a certificate for its name, from the roots the service chose.
5. Malformed input from the network is refused, never a crash, and never takes unbounded memory, time or threads.
6. Keys never appear in errors or debug output.

## Threat model and trust boundaries

The [threat model](threat-model.md) names the six sources of input, how far each is trusted, and what each may control: the network path and the resolver are untrusted, time servers are trusted for the time only as a majority and for a leap second alone, a key exchange server only for its own association, and the calling service and the host in full. The trust boundaries are the UDP sockets that carry NTP queries and replies, the TCP connections that carry NTS key exchange, and the system resolver. The service that links the crate, and the host it runs on, are inside the boundary.

## Secure design

The design applies Saltzer and Schroeder's principles, and the requirements follow from them:

- **Fail-safe defaults** (requirements 1, 5): a clock that can't bound actual time faults rather than guess; a sync with fewer than three answers, or no majority, fails and keeps the window; a bound past 1 s faults `Unsynchronized`.
- **Complete mediation** (2, 3): every reply is checked against its request, every NTS reply verified, and every answer joins the agreement before it moves a reading.
- **Separation of privilege** (1, 2): moving a reading needs a majority of servers, so one compromised server, operator or path isn't enough.
- **Least privilege** (3): an unauthenticated Kiss-o'-Death can only slow a server's polling, within limits, and an `NTSN` kiss counts only when it echoes the request's identifier. CI workflow tokens are read-only by default.
- **Least common mechanism** (3): each server has its own association, cookies and schedule, and each address its own request and identifier.
- **Economy of mechanism** (1): one port, `Clock`, and one production clock behind it.
- **Open design** (2, 4): security rests on TLS and the keys it agrees, never on secrecy of the code.
- **Limited attack surface** (5): the crate serves nothing. It opens sockets only for its own queries and key exchanges, and skips any datagram that isn't a reply to them.
- **Allowlists for input** (5): NTS records and extension fields of known types only, an unknown critical record refused; only NTPv4 with AES-SIV agreed; replies of the right length and mode only.

## Common weaknesses and their countermeasures

| Weakness | Countermeasure | Evidence |
| --- | --- | --- |
| Forged or altered time (CWE-345) | NTS authentication with AES-SIV; a reply must echo the request's identifier or origin time; the majority outvotes a lying server | NTS tests refuse an altered byte and a wrong tag: `src/nts.rs`, `tests/nts.rs`; agreement tests and properties: `src/ntp/mod.rs`, `src/ntp/select.rs` |
| Improper certificate validation (CWE-295) | rustls checks the key exchange server's certificate against Mozilla's roots or a private root; no option turns it off | `tests/nts.rs`: a local NTS server is trusted through its own root, and refused under another |
| Unauthenticated denial of service, spoofed Kiss-o'-Death | Holds capped at 1024 s, raised polls halved back, held servers asked when fewer than three are askable | Kiss-o'-Death tests: `tests/clocks.rs` |
| Uncontrolled resource consumption (CWE-400, CWE-770) | Key exchange responses capped at 64 KiB, at most eight cookies, a 1 s query deadline and 5 s key exchange deadline, at most three lookup threads a name in a server list | Unit tests in `src/nts.rs` and `src/servers.rs`; the fuzz targets assert the cookie cap |
| Crashes on malformed input (CWE-20, CWE-248) | Panics and unchecked indexing denied by lint, tests included; a panicking query or lookup fails its server alone | Four fuzz targets with AddressSanitizer, debug assertions and overflow checks: `fuzz/`; a property test of the NTP reply parser |
| Memory corruption (CWE-787, CWE-416) | Safe Rust, with `unsafe` denied except the libc call that reads the kernel's clocks, documented | The crate's lints in `Cargo.toml`, enforced by clippy in CI |
| Integer overflow in time arithmetic (CWE-190) | Saturating and checked arithmetic on `u64` nanoseconds and `i128` intermediates | Saturation tests and properties: `src/wall.rs`, `src/ntp/select.rs`, `src/ntp/packet.rs`; mutation testing |
| Weak randomness (CWE-330) | Unique identifiers and nonces from the operating system's CSPRNG, through `getrandom` | `src/nts.rs` |
| Vulnerable or untrusted dependencies (CWE-1104) | cargo audit of both lockfiles, cargo-deny, Dependabot, actions pinned by SHA | CI's `audit` and `deny` jobs |

## Evidence that this stays true

Every change reaches `main` through a pull request whose required checks run formatting, clippy with restriction lints, the tests in two profiles, 95% line coverage, mutation testing of the changed lines, cargo audit, cargo-deny, a fuzz run of every target, and CodeQL. A weekly workflow fuzzes each target for ten minutes, runs the property tests with 100,000 cases each, runs mutation testing on the whole crate, checks that the release package is reproducible, and measures branch coverage. A scheduled run that fails opens an issue. The `Clock platforms` workflow runs NTS against public servers weekly. OpenSSF Scorecard checks the repository's practices weekly.
