---
title: NTP is the only clock
type: decision
summary: "NtpClock is the only production clock. Reading chrony and the kernel needed a trusted bound and left unverified cases where chrony's report and the kernel's state disagree; NTP gives a bound by itself."
status: evolving
created: 2026-12-25
---

# NTP is the only clock

`NtpClock` is the only clock that reads actual time. The crate reads neither the kernel's error bound nor chrony. This replaces two earlier decisions, now only in the history: [chrony or NTP says when a step is measured](https://github.com/dzong-labs/bounded-clock/blob/6b089f800173fbb7a0b783efb5194b4b14e28912/docs/decisions/chrony-or-ntp-says-when-a-step-is-measured.md) and [a cross-check serves the narrower of two clocks](https://github.com/dzong-labs/bounded-clock/blob/6b089f800173fbb7a0b783efb5194b4b14e28912/docs/decisions/a-cross-check-serves-the-narrower-of-two-clocks.md). [The spec](../specs/clock.md) says what the clock does.

## The decision

- `NtpClock` asks the servers and measures its own bound.
- The crate has no clock over the kernel's `maxerror`, none that checks one against NTP, and no client for chrony's command protocol.
- No clock is chosen at startup. A caller builds an `NtpClock` with its servers.
- A clock over AWS ClockBound, which would also trust a daemon's bound, is deferred, not decided here ([#55](https://github.com/dzong-labs/bounded-clock/issues/55)).

## Alternatives

- **Keep the clock over the kernel's bound.** It needs no network and gives a narrower bound, but the bound is one the clock must trust, assumption A12 of the design it belonged to.
- **Keep it, checked against NTP.** The check catches only a disagreement large enough to separate the two readings, and needs the network that NTP alone needs.

## Why

Reading chrony and the kernel needed a trusted bound (A12) and a string of unverified cases where chrony's report and the kernel's state disagree: [#63](https://github.com/dzong-labs/bounded-clock/issues/63), [#64](https://github.com/dzong-labs/bounded-clock/issues/64), [#71](https://github.com/dzong-labs/bounded-clock/issues/71), [#80](https://github.com/dzong-labs/bounded-clock/issues/80), [#82](https://github.com/dzong-labs/bounded-clock/issues/82), [#87](https://github.com/dzong-labs/bounded-clock/issues/87), [#89](https://github.com/dzong-labs/bounded-clock/issues/89), [#91](https://github.com/dzong-labs/bounded-clock/issues/91) and [#93](https://github.com/dzong-labs/bounded-clock/issues/93). NTP gives a bound by itself.

The cost is that every host needs outbound NTP and NTS and a server list, and that readings from internet servers are tens of milliseconds wide.
