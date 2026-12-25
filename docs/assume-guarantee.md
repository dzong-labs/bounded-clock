---
title: Assume-guarantee
type: note
summary: The guarantees a bounded clock owes its callers, the assumptions each rests on, and the edge cases that test each statement.
status: evolving
---

# Assume-guarantee

## Model

These symbols carry over to the Lean statements.

- `Instant` is a physical instant. Instants are totally ordered by `≤`. Relativistic effects are ignored; they fall inside the drift bound.
- `τ : Instant → ℤ` is actual time in nanoseconds since the Unix epoch, on the clock's declared timescale (A1). A smeared timescale is non-decreasing. UTC is non-decreasing except at a leap second (Open questions). Two distinct instants can share a nanosecond.
- `Nanos` ranges over `[NANOS_MIN, NANOS_MAX]`.
- A call `c` to `now` has an invocation instant `inv c` and a return instant `ret c`, with `inv c ≤ ret c`. If it returns `Ok r`, `r` is the reading of `c`.
- A call `w` to `wait u` starts at `inv w` and resolves at `res w`, the instant the future returns `Ready` to its poller.
- Moment `x` has *passed* at instant `t` iff `τ t > x`. It has *not yet arrived* iff `τ t < x`. At `τ t = x` it is neither.
- `width r = r.latest − r.earliest`.
- A *clock* is one constructed `Clock` value in one process. A restart ends it.
- An *honest clock* is a clock whose world satisfies the trusted assumptions below.

## Guarantees

G11, commit-wait, is the guarantee the clock exists for: a cluster of machines orders its events by their stamps. The rest either support it or serve the other uses.

G1. **Well-formed.** If `now` returns `Ok r`, then `r.earliest ≤ r.latest`. Rests on no assumption. Uses: all.

G2. **Bracket.** If call `c` returns `Ok r`, then `r.earliest ≤ τ t ≤ r.latest` for some instant `t` with `inv c ≤ t ≤ ret c`. The caller doesn't learn which instant. Rests on A1–A4 and A6–A9, on A5 and A11 for `NtpClock`, and on A12 for `LinuxClock`. A `CrossCheckClock` serves either clock's reading, so it rests on both sets, A5, A11 and A12; where the two readings are apart it takes `NtpClock`'s, and a failure of A12 that separates them it absorbs. Because of the floor of G7, they must have held at every reading since the clock was built or last reset its floor, not only at `c`: an `earliest` that was wrong, but short of every later `latest`, is given again with nothing to show it (E47). Uses: all.

G3. **Verdicts.** For call `c` with `Ok r` and moment `x`: if `r.earliest > x`, then `x` has passed at every `t ≥ ret c`. If `r.latest < x`, then `x` had not yet arrived at any `t ≤ inv c`. Otherwise the clock asserts nothing about `x`. Follows from G2 and the monotonicity of `τ`. Rests on A1–A4 and A6–A9, on A5 and A11 for `NtpClock`, and on A12 for `LinuxClock`. Uses: 2, 3, 5.

G4. **Wait soundness.** If `wait u` resolves `Ok` at `res w`, then `τ (res w) > u`. The inequality is strict. Rests on A1–A4 and A6–A9, on A5 and A11 for `NtpClock`, and on A12 for `LinuxClock`. Uses: 1, 2, 5.

G5. **Wait progress.** Suppose `wait u` is pending, `u < NANOS_MAX`, and from instant `t₀` on every `now` call would return `Ok` with width at most `W`. Then the wait resolves by the first instant `t` with `τ t > u + W`, plus the scheduling slack `σ` of A10. If `r.earliest > u` already holds for the first reading the wait takes, the wait resolves `Ok` on its first poll without sleeping. Rests on A1–A4 and A6–A10, on A5 and A11 for `NtpClock`, and on A12 for `LinuxClock`. Uses: 1, 2, 5.

G6. **Wait faults.** If `wait u` resolves `Err`, the clock faulted at some instant in `[inv w, res w]`. A wait that reads a fault resolves `Err` at once; the caller decides whether to wait again. Rests on no assumption. Uses: 1, 2.

G7. **Monotone earliest per clock.** For calls `c₁`, `c₂` on the same `LinuxClock`, `NtpClock` or `CrossCheckClock` with `ret c₁ ≤ inv c₂`, both `Ok`, and actual time never stepping back between them, `r₂.earliest ≥ r₁.earliest`. The clock enforces it by never returning an `earliest` below the highest it has returned, its floor, and faulting `Regressed` when a reading's `latest` is short of it (E45, E46). On UTC, `NtpClock`, and a `CrossCheckClock` with it, resets the floor when a sync clears a leap and agrees with its window moved back a second, since actual time repeats a second there (E48). Rests on no assumption, but for that reset on A1 and A7. Uses: 2, 3, 5.

G8. **Passed stays passed per clock.** If `wait u` on a clock resolves `Ok`, every later `Ok` reading on that clock, from a call with `inv c ≥ res w`, has `r.earliest > u`, unless an `NtpClock`, or a `CrossCheckClock` on its `NtpClock`'s reset, reset its floor in between (G7): after an inserted leap, a later `earliest` can fall below a moment already waited out. Follows from G7 and the wait resolving only on a reading of that clock whose `earliest` is past `u`. Rests on no assumption, but for that reset on A1 and A7. Uses: 2, 5.

G9. **Cross-machine consistency.** For honest clocks on any machines, calls `c₁`, `c₂` with `ret c₁ ≤ inv c₂`, both `Ok`: `r₁.earliest ≤ r₂.latest`. No later honest reading anywhere calls a moment not yet arrived after an earlier one called it passed. Follows from G2 on both clocks and A1. Uses: 2, 3, 4.

G10. **Ordering.** For honest clocks on any machines, calls `c₁`, `c₂`, both `Ok`: if `r₁.latest < r₂.earliest`, then the instant `c₁` measured precedes the one `c₂` measured, so `inv c₁ < ret c₂`. The calls themselves may overlap, since each reading brackets only one instant of its call. Follows from G2 and A1. Uses: 4.

G11. **Commit-wait.** Let `s` be any `Nanos`. If `wait s` on an honest clock resolves `Ok` at `res w`, then every `Ok` reading from a call `c` on any honest clock with `inv c ≥ res w` has `r.latest > s`. With `s` taken as the `latest` of the writer's reading, every write that starts after the acknowledgement stamps later. Follows from G2, G4 and A1. Uses: 1, 5.

G12. **Lease exclusion.** Let the holder's call `c_h` return `Ok r_h` with `r_h.latest < x`. Let the grantor's call `c_g` return `Ok r_g` with `r_g.earliest > x`, or let the grantor's `wait x` resolve `Ok`. Then every instant `a ≤ inv c_h` precedes every instant `b ≥ ret c_g` (or `b ≥ res w`). Holder and grantor may be on different honest machines. Follows from G2, G4 and A1. Uses: 2.

G13. **Fault on detection.** If, at a call, the clock has detected a violation of a detectable assumption that it cannot absorb by widening, `now` returns `Err` and no pending `wait` resolves `Ok` from that state. Detectable violations are marked in the assumptions. They are not hypotheses of G2 or G4, because the clock faults instead. Rests on no assumption. Uses: all.

G14. **No reading before sync.** No clock gives an `Ok` reading before a sync that meets the quorum rule of A2. A clock synced over NTP or NTS syncs when it's built, so none exists unsynced; one that reads the kernel's synchronized clock faults while the kernel reports it unsynchronized. Rests on no assumption. Uses: all, after restarts.

G15. **Width cap.** If a maximum width `W_max` is configured, every `Ok` reading has `width r ≤ W_max`. A reading that would be wider is an `Err`. Rests on no assumption. Uses: 6.

## Assumptions

Each assumption is either *trusted* (the clock cannot see it fail; a failure can break a guarantee silently) or *detectable* (the clock can see some failures and must fault or widen, per G13). No assumption concerns the system clock. No assumption bounds network delay or its asymmetry.

A1. **Declared timescale.** Each clock declares its timescale, and its guarantees hold against it. *UTC*: Unix time as NTP and NTS deliver it. An inserted leap repeats a second, a deleted one skips a second, and servers announce a leap with the leap indicator. *Smeared*: UTC with each leap spread over a published window, such as 24 hours linear from noon to noon, so time never repeats or skips. Near a leap the two differ by up to a second. A source on a different timescale from its clock is faulty near a leap. Clocks whose readings are compared (G9–G12) share one timescale. Trusted.

A2. **Quorum of correct sources.** In every sync the clock uses, at least three sources answer, and at most `f` of the `n` that answered are faulty, with `2f < n`: the correct sources are a majority. A source is correct iff every timestamp it sends lies within its declared root distance of `τ` at the instant it was taken. The count is detectable: with one or two answers the sync fails with `TooFewAnswers`, and with none as E11 says. The majority is trusted, and detectable in part: if no point is covered by more than half the source intervals, the correct sources are not a majority, and the sync fails with `Disagree`. Sources reporting leap indicator 3, stratum 0 or 16, or a kiss code are excluded before counting.

A3. **Causality.** A request is received by the server no earlier than it is sent. The reply is sent no earlier than the request is received, and received no earlier than it is sent. Delay is otherwise unbounded and may be asymmetric. Trusted. Detectable in part: a sample whose implied interval is empty is discarded.

A4. **Authentic, fresh replies.** A reply accepted for a request was produced by the intended server for that request. For NTS sources this rests on the NTS-KE handshake and the AEAD over the unique identifier. For plain NTP it rests only on the origin timestamp, so a plain source reachable by an attacker counts toward `f`. Trusted for the cryptography. Detectable for mismatched, duplicated or failed-authentication replies, which are discarded.

A5. **Drift bound.** The source `m : Instant → ℤ` that `NtpClock` ages its samples on, `TimeSource::unslewed`, is non-decreasing and, for instants `a ≤ b` in one clock, `(1 − ρ)(τ b − τ a) ≤ m b − m a ≤ (1 + ρ)(τ b − τ a)` for the configured `ρ`. No time service adjusts it. The inequality is asked only of instants with no suspend between them: across one the source counts what the kernel adds, which nothing bounds, and the clock faults instead (A6). On Linux it is `CLOCK_MONOTONIC_RAW` plus the time suspended, `CLOCK_BOOTTIME` less `CLOCK_MONOTONIC`, so `ρ` bounds the host's oscillator as the kernel calibrated it at boot, which chrony's frequency correction doesn't improve. A virtual machine whose raw clock is calibrated worse than `ρ` breaks A5. Trusted. Detectable in part. When every pair of samples in the window allows one rate, the measured range, and all of it lies outside what A5 permits, A5 or a sample's bound is broken: the clock faults `Drifted` until the window's samples no longer show it (E43). A sample that doesn't overlap the window faults too. It isn't detected with fewer than two samples, as before the first resync and after the window restarts; when the range is too wide to exclude the limit, its bounds large against the span times the excess; or when the pairs' ranges don't meet, as when the rate varies by more than the bounds allow: at 800 then 900 ppm, with 1 ms bounds and 64 s between samples, the window restarts, and readings can miss actual time until the next sync; an `earliest` past actual time given then lasts until actual time passes it or a reading faults `Regressed` (E47). The evidence is also lost with the older samples, which a step of the system clock past the jump limit drops, and a leap that restarts the window. A host that stays this far out at a steady rate, with no such step or leap, keeps faulting.

A6. **Pauses, suspends and steps.** The clocks may not count paused time (a virtual machine paused or migrated), count a suspend only as well as the platform estimates the time slept, and the system clock can be stepped. Detectable: a suspend changes `TimeSource::monotonic` less `TimeSource::awake`, `CLOCK_BOOTTIME` less `CLOCK_MONOTONIC` on Linux, which nothing else changes, and no sample or reference is read across a change ([suspends](specs/clock.md#suspends)). Trusted: a suspend adds to that difference more than twice the longest time a moment's reads of the two clocks are held apart. One that adds less, or nothing, isn't told, and readings can miss actual time by the time slept without a fault (E56). Detectable too: the system clock, kept on time by the operating system, keeps counting through a pause the platform doesn't tell of, so a pause shows as the system clock jumping against the monotonic source, `TimeSource::monotonic`, as a step does. That source is slewed as the system clock is, `CLOCK_BOOTTIME` on Linux, so a time service's slew isn't a jump; samples age on the unslewed source of A5. The clock widens its readings by a jump up to a configured limit and faults past it. Where the kernel keeps the synchronized clock and reports its own error bound, the clock reads that instead. Trusted for a jump the system clock itself misses. Also trusted, since the clock can't observe it: across a span that holds a pause the clocks don't count, the system clock moves back, by step or slew, by no more than the drift allowance a bound grows by over that span (`Drift::grown` of its unslewed time), less what the monotonic source counted over it beyond the unslewed one, which is negative when it counted less. Where the time service corrects the monotonic source's frequency, so that it counts actual time, that difference is the unslewed clock's own shortfall, so a step back can hide a pause even within the allowance. This is a known limitation. A larger move back hides the pause from the jump check, and a reading can miss actual time without a fault (E39). It arises only where the clocks miss a pause: off Linux, where all three are `Instant`, or in a virtual machine pause they don't count. An uncounted, undetected pause makes `latest` too small, which breaks G2 for uses 1, 2 and 3.

A7. **Leap knowledge.** On UTC, the clock learns of a leap from the leap indicator of the servers it syncs with, on the last day of the month. A leap can occur at any month end and can be an insertion or a deletion. The clock faults while a leap may lie within a reading, until it has synced again after the leap. Trusted that a quorum announces the leap in time.

A8. **Era anchor.** `τ` lies within one NTP era of a known floor `F`: `F ≤ τ t < F + 2³² s`. The clock resolves the 32-bit NTP seconds field against `F`. Trusted. A wrong era shows up as a faulty source under A2.

A9. **Range.** `NANOS_MIN ≤ τ t ≤ NANOS_MAX` at every instant the clock is used. Trusted.

A10. **Scheduling.** The process runs, and the executor polls a woken future within slack `σ`. Trusted. Used only for progress (G5).

A11. **Steady rate.** A clock that measures its drift allowance from its window, as `NtpClock` does, assumes two things of the unslewed source's rate beyond A5. *Steady across the window*: between the window's samples, `m` runs at one rate `ν` against actual time. For the instants `a`, `b` at which any two samples were taken, `(τ b − τ a) − (m b − m a) = ν · (m b − m a)`. A steady line needn't pass through whole nanoseconds, so here `τ` is read more finely than `ℤ`, as the Lean statement reads it in units of `1/q` ns. *Within the floor during a read*: the `baseline` is the unslewed span from the window's oldest sample to its newest. Over that much unslewed time past the newest sample, the rate stays within 20 ppm (`FLOOR_PPB`) of `ν`. For a read at unslewed time `e` past the newest sample, let `e′ = min(e, baseline)` and let `d` be the actual time that passes while `m` counts `e′`. Then `|(d − e′) − ν · e′| ≤ 20 ppm · e′`. Past the baseline, A5 alone bounds the rate. A window that can't measure has no baseline, and A5 alone covers it. `LinuxClock` measures no rate and needs neither A5 nor this; A12 covers its system clock.

A violation can make a reading miss actual time without a fault (E40). A rate that changes within the window can put the measured range off the actual rate, and one that wanders past the floor during a read outgrows the allowance. Trusted. Detectable in part, and only after the fact. When the next sample doesn't overlap the window, that resync faults `Drifted`, restarts the window and returns the allowance to the drift limit, unless the window with it measures past A5's limit, which keeps it (E43). Readings taken before it may already have missed. A miss too small to take the next sample off the window isn't seen. The jump check doesn't see a rate change: it compares the system clock with the monotonic source, not the unslewed one.

A12. **Kernel bound.** On Linux, `LinuxClock` takes the kernel's `maxerror`, which chrony writes, as the bound of the system clock's error, but for the steps it carries. chrony doesn't detect a step it didn't make that is under 10 s, and rewrites `maxerror` from its own estimate before it has measured the step, so the kernel's bound gives no sign of when a step is measured. The clock carries each step it sees, whole, until chrony shows it has measured after it. First, chrony selects a source, and every sample of every source that has any, reachable or not, was taken after the latest step: in chrony's `sources` and `sourcestats` reports, the age of a source's latest sample plus its regression's span is short of the step's age by more than 2 s and the step carried, rounded up to a second. chrony reports both in whole seconds, and dates a sample taken before a step back by the stepped clock, so the sample looks younger by the step. Then chrony has made a reference update since, as `tracking`'s `Last offset`, `RMS offset` and `Update interval`, which chrony sets only at a reference update show. Every read from the first to this one, each ending within 2 s of the start of the one before, finds the same of the sources that then have samples, each among those the first checked. The sources chrony marks combined don't say what its latest update combined, since chrony reselects without an update. `Ref time` is no such mark: chrony fuzzes it by up to a second, and moves it at any change of frequency or offset, measured or not. Trusted: an estimate chrony makes only from measurements taken after the last step is within the `maxerror` it writes; while chrony's estimate still rests on measurements from before a step the clock carries, the system clock is off by no more than the `maxerror` it writes plus the step; chrony takes in each measurement within 4 s of making it; chrony shifts the measurements it holds by any step it makes itself, so those from before the step count as taken on the stepped clock ([#87](https://github.com/dzong-labs/bounded-clock/issues/87)); and what answers on `127.0.0.1:323` or `[::1]:323` is chronyd (one that isn't steering the clock can release a carried step, [#91](https://github.com/dzong-labs/bounded-clock/issues/91)). None of this is asked of a reading after a suspend until chrony's estimate rests only on samples taken since it: the clock serves none before then (A6). Known limitation: a process that starts after a suspend has no earlier moment to compare with, so where chrony's estimate still rests on samples from before it, its readings can miss actual time by the error of the kernel's estimate of the time slept, without a fault (E57). Trusted: the `maxerror` the kernel gives bounds the system clock at the instant it is read, and from then, steps aside, the system clock gains or loses on actual time less than an eighth of what the monotonic clock counts: chrony slews it only through the kernel's tick, held within 10% of nominal, and its frequency, held within 500 ppm. The clock widens each reading by that much, as [the Linux clock](specs/clock.md#the-linux-clock) section of specs/clock.md says. Known limitation: chrony sets the slew toward a new estimate before it writes that estimate's `maxerror`. Where the new estimate allows the system clock to be further out than the old `maxerror` does, a reading that reads the kernel between the two can miss actual time without a fault, by up to what chrony has slewed past the old bound ([#89](https://github.com/dzong-labs/bounded-clock/issues/89)). Trusted: a chrony report, though read one source at a time, misses nothing a snapshot would show. Detectable in part: chrony unreachable at construction fails `SystemClock::prime` and `LinuxClock::prime`, and unreachable later, the clock keeps the carry and `ClockStatus` says since when. A reply that doesn't parse counts as unreachable, never as a report. Known limitation: the clock sees the system clock only at its readings and refreshes. Where chrony measures a step neither has seen above its uncertainty, and a later step undoes it before one does, readings can miss actual time by up to that step, without a fault (E53). Known limitation: with a `refclock` or a `filter` source, chrony can blend measurements from before a step into a sample it dates after the step, so the clock can stop carrying the step too early, and readings can miss actual time without a fault ([#80](https://github.com/dzong-labs/bounded-clock/issues/80)). Known limitation: with an `xleave` or `peer` source, or a `maxdelay` above 4 s, a source that had no samples at the release can add one from before the step, and any source can when a restarted chrony reloads an old dump, so readings can miss actual time without a fault ([#82](https://github.com/dzong-labs/bounded-clock/issues/82)). Known limitation: a process that starts after a step chrony hasn't yet measured has no earlier moment to compare with, so it can't know of the step, and its readings can miss actual time by up to the step, without a fault, until chrony's estimate rests only on samples taken after the step; an `earliest` past actual time given then lasts until actual time passes it or a reading faults `Regressed` (E41, E47). A `CrossCheckClock` sees such a step when it separates the kernel's reading from NTP's, and carries how far NTP's reading reaches from the system clock, `maxerror`, and what the system clock may have slewed since it was read, until chrony has measured after it (E49); one that leaves them overlapping it doesn't see (E50). Known cost: a step chrony makes itself is carried as another's would be, and chrony corrects its samples on its own step instead of dropping them, so the carry lasts until every source's regression has passed the step, at chrony's longest polls for hours, and a step of 1 s or more faults readings `Unsynchronized` for that time; operators limit `makestep` to startup, as `makestep 1 3`. Releasing a carry needs the refresher running, or `refresh` called as `refresh_interval` says: a second apart while a step is carried. Between chrony's writes, including while chrony is down, the kernel grows `maxerror` by 500 µs a second. Trusted that the system clock stays within that 500 ppm of actual time then, what chrony was still slewing out being in the bound it wrote. A12 holds only where chrony keeps the kernel's clock. chrony turns the kernel's PLL off when it starts, so a kernel whose PLL is on, as systemd-timesyncd, and ntpd unless its kernel discipline is off, leave it when they slew, isn't chrony's: it faults `Unsynchronized`. `LinuxClock::prime` fails on it, as it does with no chrony to ask, and `SystemClock` then takes NTP where it has servers, or fails at construction. Known limitation: systemd-timesyncd steps an offset of 0.4 s or more without turning the PLL on, and writes a `maxerror` of 0. Until its next adjustment, a poll later, 32 s by default, and longer while that brings no reply, a process that starts where something answers as chrony takes that `maxerror` for chrony's, and its readings can miss actual time by timesyncd's error in measuring the offset, less what the kernel has grown the bound since, without a fault ([#93](https://github.com/dzong-labs/bounded-clock/issues/93)). A clock already running sees the step and carries it.

| Guarantee | Assumptions |
| --- | --- |
| G1 | none |
| G2 | A1–A4, A6–A9; A5 and A11 for `NtpClock`, A12 for `LinuxClock` |
| G3 | A1–A4, A6–A9; A5 and A11 for `NtpClock`, A12 for `LinuxClock` |
| G4 | A1–A4, A6–A9; A5 and A11 for `NtpClock`, A12 for `LinuxClock` |
| G5 | A1–A4, A6–A10; A5 and A11 for `NtpClock`, A12 for `LinuxClock` |
| G6 | none |
| G7 | none; A1 and A7 for the leap reset |
| G8 | none; A1 and A7 for the leap reset |
| G9 | A1–A4 and A6–A9 on both clocks, A5 and A11 on an `NtpClock`, A12 on a `LinuxClock`, one timescale |
| G10 | A1–A4 and A6–A9 on both clocks, A5 and A11 on an `NtpClock`, A12 on a `LinuxClock`, one timescale |
| G11 | A1–A4 and A6–A9 on both clocks, A5 and A11 on an `NtpClock`, A12 on a `LinuxClock`, one timescale |
| G12 | A1–A4 and A6–A9 on both clocks, A5 and A11 on an `NtpClock`, A12 on a `LinuxClock`, one timescale |
| G13 | none |
| G14 | none |
| G15 | none |

For a `CrossCheckClock`, G2–G5 and G9–G12 rest on the assumptions of both its clocks, A1–A12.

## Edge cases

E1. **Wait at the moment itself.** `τ t = u` exactly. `wait u` must not resolve `Ok`. Tests G4's strictness. A non-strict G4 breaks G11: a later stamp could equal `s`.

E2. **Zero-width reading.** `r.earliest = r.latest = x`. G1 allows it. Moment `x` is neither passed nor not yet arrived; `x − 1` has passed; `x + 1` has not arrived. Tests G1, G3.

E3. **Reading edge equals the moment.** `r.earliest = x`: `x` has not certainly passed. `r.latest = x`: `x` has not certainly not arrived. Tests G3.

E4. **Touching readings.** `r₁.latest = r₂.earliest`. G10 does not apply: the measured instants may share a nanosecond or come in either order. Tests G10's strictness.

E5. **Wait for a moment already passed.** `wait u` where the first reading has `r.earliest > u`. Resolves `Ok` on first poll. Tests G5.

E6. **Wait for `NANOS_MAX`.** No reading can have `earliest > NANOS_MAX`. The wait never resolves `Ok`; it pends or resolves `Err`. Tests G4, and G5's hypothesis `u < NANOS_MAX`.

E7. **Wait for `NANOS_MIN` or a pre-epoch moment before first sync.** No reading exists, so it does not resolve `Ok` until a sync completes. Tests G14.

E8. **Upper overflow.** The sync's upper bound plus inflated elapsed time exceeds `NANOS_MAX`. `latest` saturates to `NANOS_MAX`. It must not wrap. Tests G1, G2.

E9. **Lower underflow.** The lower bound minus slack falls below `NANOS_MIN`. `earliest` saturates to `NANOS_MIN`. Tests G1, G2.

E10. **Long time since sync.** Width grows by about `2ρ` per unit of elapsed time. Without `W_max` the reading stays `Ok` and wide, and E8 applies eventually. With `W_max`, `Err` once the width exceeds it. Width exactly `W_max` is `Ok`. Tests G2, G15.

E11. **Zero sources.** None configured, or none answers. `Err`. Tests G13, G14.

E12. **One or two sources.** A2 cannot hold, even when every source is correct. The sync fails with `TooFewAnswers`. Tests G13, G14.

E13. **No correct majority, `2f ≥ n`.** A2 does not hold. Its check may fail the sync with `Disagree`, but whenever more than half the source intervals cover some point, faulty ones alone or with correct ones, the result can miss `τ`, and the clock cannot tell. Tests G13.

E14. **Three sources, some disjoint.** Pairwise disjoint: no point is covered by two, and the sync fails with `Disagree`. Two overlapping and one apart: the result is where the two overlap, containing `τ` when they are correct, and the third is named a falseticker. One overlapping two that don't overlap each other: the result runs from the lowest point two cover to the highest, across the gap, and no source is named a falseticker. Tests G2, G13.

E15. **Intervals touching at one point.** Source intervals `[a, b]` and `[b, c]` overlap at `b`. Intervals are closed; ties sort starts before ends. Treating them as half-open excludes `b` and can fault wrongly or drop `τ`. Tests G2.

E16. **All delay on one leg.** The whole round trip is outbound, or the whole is inbound. `τ` sits at an end of the sample's interval. The interval must include both ends. Tests G2.

E17. **Empty sample interval.** The server's reported processing time exceeds the measured round trip. The sample is discarded, not clamped. Tests G1, G2 under A3.

E18. **Mismatched or replayed reply.** The origin timestamp or NTS unique identifier does not match an outstanding request. Discarded. Tests G2 under A4.

E19. **Unsynchronized source.** Leap indicator 3, stratum 0 or 16, or a kiss code. Excluded before counting. Tests G2 under A2.

E20. **System clock stepped during `now`.** Forward or back, by any amount. No effect on the reading. Tests G2.

E21. **System clock stepped during `wait`.** A forward step must not resolve the wait early. A backward step must not delay it past G5's bound. Tests G4, G5.

E22. **Suspend across a wait's target.** The machine suspends before `u` and resumes after. The wait ends with the fault if it reads before the clock has measured again; if the clock has, it resolves `Ok` once `earliest` is past `u`. Tests G4, G13.

E23. **Reading right after resume.** Every clock faults `Unsynchronized`: an `NtpClock` until its next sync, a `LinuxClock` until chrony has measured after the suspend. A `CrossCheckClock` serves the side that reads again first, unchecked (E51). Tests G2, G13.

E24. **Signalled migration.** The platform reports a monotonic discontinuity. `Err` until resync. Tests G13.

E25. **Inserted leap second, UTC.** From when the leap may lie within a reading until the clock syncs after it, `now` faults. After that, readings bracket `τ`, and G7's floor starts again. Tests G2, G13, and G11 across the repeated second (Open questions).

E26. **Deleted leap second, UTC.** Same as E25 with the opposite sign: the clock faults across the skipped second. Tests G2, G13.

E27. **Leap at an unusual month end.** A leap at the end of a month other than June or December. Handled the same way. Tests A7.

E28. **Missed leap announcement.** Too few sources announce a leap. The clock doesn't know to fault, and a reading across the leap can be off by a second. Tests G2 under A7.

E29. **Source on the other timescale.** A smearing source used by a UTC clock, or a UTC source used by a smeared clock, is off by up to one second near a leap. It counts as faulty. Tests G2 under A1, A2.

E30. **NTP era rollover.** Timestamps after 2036-02-07 wrap the 32-bit seconds field. They resolve against `F`. Tests G2 under A8.

E31. **Restart between acknowledgement and next write.** The new clock syncs when it is built (G14). Its first `Ok` reading satisfies G2, so G11 holds across the restart. Its `earliest` may be below the old clock's last `earliest`. Tests G11, G14, and G7's per-clock scope.

E32. **Overlapping calls on one clock.** Two threads call `now` concurrently. G7 does not order them. Tests G7's hypothesis `ret c₁ ≤ inv c₂`.

E33. **Stamp taken from `earliest`.** A writer stamps with `earliest` and waits on it. A later writer's `latest` can then fall below the stamp's reading's `latest`, and its own stamp `earliest` can fall below the first stamp. G11 is stated for `latest`. Tests G11.

E34. **Holder paused after reading.** The holder reads `latest < x`, is suspended, and acts after `x`. G12 covers only instants up to `inv c_h`. The overlap is outside the guarantee. Tests G12's scope.

E35. **Drift exactly at `ρ`.** The bound is closed. Readings remain sound. Tests G2 under A5.

E36. **Transient fault during a wait.** The clock faults once, then recovers. The wait resolves `Err` at the fault; it never resolves `Ok` from a reading taken in fault. Tests G6, G13.

E37. **Leap second, smeared.** Readings bracket smeared `τ` straight through the window, without a fault. Tests G2, and G11 across the window.

E38. **Mixed timescales across machines.** A UTC clock and a smeared clock compare readings near a leap. G9–G12 don't apply. Tests A1's shared-timescale condition.

E39. **Pause hidden by the system clock moving back.** The clocks miss a pause, and over the same span the system clock moves back by more than the drift allowance leaves. A 5 ms pause followed by a 5 ms step back leaves `latest` 4,999,000 ns short of actual time. Over 1,000 s the unslewed clock counts 500 ms short, the whole allowance; a 5 ms pause with a 5 ms step back then leaves `latest` about 4,999,000 ns short, though the step is within the allowance. Neither faults. A known limitation of A6. Tests G2 under A6.

E40. **Wander past the floor.** Two exact samples 1,000 s apart measure 0 ppm, so the allowance is the 20 ppm floor. Over the next second the unslewed source counts 30 ppm slow, within A5. The bound grows by 20,000 ns while 30,000 ns more actual time passes than the unslewed source counted, so `latest` falls about 10,000 ns short of actual time. Nothing faults until a resync whose sample doesn't overlap the window. Tests G2 under A11.

E41. **Started after an unmeasured step.** `date -s` steps the system clock 5 ms ahead, and chrony's next write restores its old `maxerror` of 0.3 ms. A process that starts then builds a `LinuxClock` whose reference moment is after the step, so it carries nothing, and its `earliest` can stay up to about 4.7 ms past actual time until chrony's estimate rests only on samples taken after the step, and nothing faults. The floor then keeps it until actual time passes it, unless a reading ends short of it and faults `Regressed` (E47). A known limitation of A12, for a `LinuxClock` alone; a `CrossCheckClock` is E49 or E50. Tests G2 under A12.

E42. **Slew.** chrony corrects a 100 ms offset at boot by slewing `CLOCK_BOOTTIME` with the system clock at 83,333 ppm for 1.2 s, far past `ρ`. The jump check sees no jump, and the sample ages on the unslewed source, so the reading still brackets. Aged on the slewed clock, it would miss by about 89 ms without a fault. Tests G2 under A5.

E43. **Rate past the limit.** The unslewed clock runs 800 ppm fast, past `ρ`, and two samples 64 s apart with 1 ms bounds don't overlap. The range they measure lies wholly past the limit, so the window keeps both instead of restarting, and `now` and the resync fault `Drifted`; a restart would read from the fresh sample alone, grown at `ρ`, and miss actual time. Once the clock is back within `ρ`, the samples' ranges stop meeting, the window restarts and the clock reads again, unless the new reading ends short of the floor (E46). A host still past `ρ` escapes the fault the same way when its rate varies, 800 then 900 ppm, and also when a step of its system clock or a leap drops the older samples; readings can then miss actual time until the next sync, and an `earliest` past actual time lasts as in E47. Tests G13 under A5.

E44. **Pause between syncs.** The clocks miss a pause between two syncs. The system clock keeps counting through it, so the jump check widens the older sample, but the pause is also actual time the unslewed clock didn't count: a pause long against the span between the samples and their bounds measures past `ρ`, and `NtpClock` faults `Drifted` until the window's samples no longer show it. So does a single older sample that a new one disagrees with, which can't tell a wrong sample from a wrong clock. Tests G13.

E45. **`earliest` steps back underneath.** On a healthy Linux host the kernel adds 500 µs to `maxerror` once a second, so two readings a microsecond apart can differ by that in the raw `earliest`. The clock gives the earlier `earliest` again. Tests G7.

E46. **A reading short of the floor.** A sample half a second behind restarts the window. The new reading ends before an `earliest` already given: `Regressed`, until the reading's own `earliest` reaches the floor. A `latest` past the floor isn't enough, and a `status()` neither raises the floor nor keeps the fault. Tests G7, G13.

E47. **A wrong `earliest` carried forward.** A reading whose `earliest` is past actual time raises the floor, the error ends, and later `latest`s are still past the floor. Their `earliest` stays wrong until actual time passes it, and nothing faults. A later raw reading that ends short of the floor is caught only if `now` reads it: after a resync behind the floor, with no `now` until `latest` has passed it, the next one is `Ok` with `earliest` at the floor, since `status()` keeps no fault. Tests G2.

E48. **A leap announced in its last second.** A reading is given just before the month ends, then a sync first announces the inserted leap, and the next moves the window back. The floor is past the repeated second, and is reset. Tests G7, G8, E25.

E49. **Unmeasured step, cross-checked.** E41's process, with a step of 500 ms and a `CrossCheckClock` whose NTP reading is ±10 ms. The two readings are apart, so the first reading raises the kernel side's carry to about 510 ms, the distance from the system clock to the far edge of NTP's, plus `maxerror`, what the system clock may have slewed since it was read, and the moment's uncertainty, and serves NTP's. The kernel side then holds actual time whatever `maxerror` chrony writes next, and while it slews out a correction it had already started, until it releases the carry, once it has measured after that reading. Tests G2 under A12.

E50. **A step that still overlaps.** The same with a step of 5 ms: the kernel's reading, about 4.7 ms past actual time, overlaps NTP's, is the narrower, and is served. Nothing faults. A reading can so miss by up to twice NTP's bound. A known limitation of the cross-check. Tests G2 under A12.

E51. **One side lost, cross-checked.** A `CrossCheckClock`'s kernel side faults `Unsynchronized`, or its `NtpClock` does, as in a long sync outage. The other side's reading is served with nothing to check it, so it rests on that side's assumptions alone: E50's step, however large, is served while NTP is faulted. No reading faults for it; `status()` names the faulted side in `unchecked`. Tests G2, G13.

E52. **Leap second, cross-checked.** A leap is announced for the month's end. From the month's last second the `NtpClock` faults `Unsynchronized` until a sync past the leap, so a `CrossCheckClock` serves the kernel's reading alone, unchecked (E51), and `LinuxClock` doesn't handle leaps ([#71](https://github.com/dzong-labs/bounded-clock/issues/71)). A false leap from one accepted server does the same from the month's end until a sync clears it. A known limitation. Tests G2 under A1.

E53. **A step undone unseen.** The system clock is stepped 5 ms, chrony measures the step and slews it out, and the clock is stepped back 5 ms, all between two of a `LinuxClock`'s readings and refreshes, or while none sees the first step above its uncertainty. The system clock is now 5 ms behind actual time, and stands against the monotonic clock where the reference has it, so nothing is carried and a reading misses, without a fault. Reading often narrows the window, and the refresher bounds it to its period. A known limitation of A12. Tests G2 under A12.

E54. **Released during a cross-checked reading.** A `CrossCheckClock`'s kernel side carries a 5 ms step chrony has measured. A reading reads the kernel, then chrony updates and a refresh releases the carry before the reading uses it. Its `maxerror` of 0.3 ms and its system clock are from before the update, so it keeps the 5 ms, and would miss actual time by about 4.7 ms without it. A further 3 ms step it sees adds to the 5 ms. Tests G2 under A12.

E55. **A suspend the kernel counts short.** The host sleeps 8 hours and the kernel, by a drifted RTC, puts the sleep 1.44 s short. The system clock and `CLOCK_BOOTTIME` both miss that much, so the jump check sees nothing, and an older sample or `maxerror` would leave readings behind actual time. The time suspended has changed, so the clocks fault until a sync, or chrony, has measured after it. Tests G2, G13 under A6.

E56. **A suspend too short to show.** The kernel times a sleep by an RTC that counts whole seconds and adds nothing for one under a second. Neither the time suspended nor the system clock moves, so nothing is told, and readings are behind actual time by the sleep until a sync or chrony measures it. A known limitation of A6. Tests G2 under A6.

E57. **Started after a suspend.** E55's host, with a process that starts after the resume and before chrony has measured. Its `LinuxClock` has no moment from before the suspend, the kernel is still synchronized with the `maxerror` it had, and its readings miss actual time by up to the 1.44 s, without a fault, until chrony's estimate rests only on samples taken since. An `NtpClock` syncs when it is built, so it reads actual time. A known limitation of A12, for a `LinuxClock` alone; a `CrossCheckClock` sees it as E49 or E50. Tests G2 under A12.

## Non-guarantees

- No reading says anything about instants after its call returns. The caller owns the gap between reading and action, including pauses.
- No accuracy. Width is unbounded unless `W_max` is configured.
- `latest` is not monotone. It can shrink after a sync.
- `earliest` is monotone only within one clock (G7), not across clocks, processes, restarts or machines.
- No unique stamps. Two writers can get equal `latest` values; ties are the caller's to break.
- Overlapping readings imply no order.
- An `Err` carries no information about time. After an `Err`, a moment's status is unknown.
- A wait may resolve `Ok` arbitrarily late beyond G5's conditions. Late is safe.
- No progress when sources are unreachable.
- On UTC, no reading across a leap second. The clock faults instead, from when a leap may lie within a reading until it syncs after it.
- No conversion between timescales. Readings from clocks on different timescales can't be compared near a leap.
- The clock neither reads nor sets the system clock.
- Nothing holds when a trusted assumption fails undetected: more than `f` consistent liars, an uncounted pause, a suspend too short to show, drift outside `ρ`, a rate that wanders past the floor, a step or suspend chrony hasn't measured in a process that started after it, unless a cross-check sees it, a step chrony measures and another undoes before a reading sees it, and a wrong `NtpClock` reading that a `CrossCheckClock` serves over a right kernel one. An `earliest` already given stays in later readings after the failure ends (E47).
- Snapshot safety covers only writes that start after the moment has passed. Writes in flight before that are the store's concern, handled by commit-wait.

## Open questions

- **Commit-wait across an inserted leap, on UTC.** Unix time repeats a second at an inserted leap. Suppose a wait resolves in the last second before the leap, and the next write is stamped in the repeat of that second: its stamp can be below the first. The clock faults while the leap may lie within a reading; whether that fault lasts long enough to prevent this is unproven.
