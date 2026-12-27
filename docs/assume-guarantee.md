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
- `τ : Instant → ℤ` is actual time in nanoseconds since the Unix epoch, on the clock's declared timescale (A1). A smeared timescale is non-decreasing. UTC is non-decreasing except at a leap second (E25, E26). Two distinct instants can share a nanosecond.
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

G2. **Bracket.** If call `c` returns `Ok r`, then `r.earliest ≤ τ t ≤ r.latest` for some instant `t` with `inv c ≤ t ≤ ret c`. The caller doesn't learn which instant. Rests on A1–A9 and A11. Because of the floor of G7, they must have held at every reading since the clock was built, not only at `c`: an `earliest` that was wrong, but short of every later `latest`, is given again with nothing to show it (E47). Uses: all.

G3. **Verdicts.** For call `c` with `Ok r` and moment `x`: if `r.earliest > x`, then `x` has passed at every `t ≥ ret c`. If `r.latest < x`, then `x` had not yet arrived at any `t ≤ inv c`. Otherwise the clock asserts nothing about `x`. Follows from G2 and the monotonicity of `τ`. An inserted UTC leap second breaks that monotonicity; there G3 follows from G2 and A7, since the clock gives no reading across the repeated second (E25). Rests on A1–A9 and A11. Uses: 2, 3, 5.

G4. **Wait soundness.** If `wait u` resolves `Ok` at `res w`, then `τ (res w) > u`. The inequality is strict. Rests on A1–A9 and A11. Uses: 1, 2, 5.

G5. **Wait progress.** Suppose `wait u` is pending, `u < NANOS_MAX`, and from instant `t₀` on every `now` call would return `Ok` with width at most `W`. Then the wait resolves by the first instant `t` with `τ t > u + W`, plus the scheduling slack `σ` of A10. If `r.earliest > u` already holds for the first reading the wait takes, the wait resolves `Ok` on its first poll without sleeping. Rests on A1–A11. Uses: 1, 2, 5.

G6. **Wait faults.** If `wait u` resolves `Err`, the clock faulted at some instant in `[inv w, res w]`. A wait that reads a fault resolves `Err` at once; the caller decides whether to wait again. Rests on no assumption. Uses: 1, 2.

G7. **Monotone earliest per clock.** For calls `c₁`, `c₂` on the same clock with `ret c₁ ≤ inv c₂`, both `Ok`, `r₂.earliest ≥ r₁.earliest`, whatever actual time does between them. The clock enforces it by never returning an `earliest` below the highest it has returned, its floor, and faulting `Regressed` when a reading's `latest` is short of it (E45, E46). Nothing resets the floor, at a leap second included. Rests on no assumption. Uses: 2, 3, 5.

G8. **Passed stays passed per clock.** If `wait u` on a clock resolves `Ok`, every later `Ok` reading on that clock, from a call with `inv c ≥ res w`, has `r.earliest > u`. Follows from G7 and the wait resolving only on a reading of that clock whose `earliest` is past `u`. Rests on no assumption. Uses: 2, 5.

G9. **Cross-machine consistency.** For honest clocks on any machines, calls `c₁`, `c₂` with `ret c₁ ≤ inv c₂`, both `Ok`: `r₁.earliest ≤ r₂.latest`. No later honest reading anywhere calls a moment not yet arrived after an earlier one called it passed. Follows from G2 on both clocks and A1. Uses: 2, 3, 4.

G10. **Ordering.** For honest clocks on any machines, calls `c₁`, `c₂`, both `Ok`: if `r₁.latest < r₂.earliest`, then the instant `c₁` measured precedes the one `c₂` measured, so `inv c₁ < ret c₂`. The calls themselves may overlap, since each reading brackets only one instant of its call. Follows from G2 and A1. Uses: 4.

G11. **Commit-wait.** Let `s` be any `Nanos`. If `wait s` on an honest clock resolves `Ok` at `res w`, then every `Ok` reading from a call `c` on any honest clock with `inv c ≥ res w` has `r.latest > s`. With `s` taken as the `latest` of the writer's reading, every write that starts after the acknowledgement stamps later. Follows from G2, G4 and A1. Uses: 1, 5.

G12. **Lease exclusion.** Let the holder's call `c_h` return `Ok r_h` with `r_h.latest < x`. Let the grantor's call `c_g` return `Ok r_g` with `r_g.earliest > x`, or let the grantor's `wait x` resolve `Ok`. Then every instant `a ≤ inv c_h` precedes every instant `b ≥ ret c_g` (or `b ≥ res w`). Holder and grantor may be on different honest machines. Follows from G2, G4 and A1. Uses: 2.

G13. **Fault on detection.** If, at a call, the clock has detected a violation of a detectable assumption that it cannot absorb by widening, `now` returns `Err` and no pending `wait` resolves `Ok` from that state. Detectable violations are marked in the assumptions. They are not hypotheses of G2 or G4, because the clock faults instead. Rests on no assumption. Uses: all.

G14. **No reading before sync.** No clock gives an `Ok` reading before a sync that meets the quorum rule of A2. A clock syncs when it's built, so none exists unsynced. Rests on no assumption. Uses: all, after restarts.

G15. **Width cap.** Every `Ok` reading has `(latest − earliest) / 2 ≤ 1 s`, rounded down (`MAX_BOUND`). A reading that would be wider is an `Err`. Rests on no assumption. Uses: 6.

## Assumptions

Each assumption is either *trusted* (the clock cannot see it fail; a failure can break a guarantee silently) or *detectable* (the clock can see some failures and must fault or widen, per G13). Two concern the system clock: A6, for a pause, and A8, for the NTP era. No reading takes actual time from it. No assumption bounds network delay or its asymmetry.

A1. **Declared timescale.** Each clock declares its timescale, and its guarantees hold against it. *UTC*: Unix time as NTP and NTS deliver it. An inserted leap repeats a second, a deleted one skips a second, and servers announce a leap with the leap indicator. *Smeared*: UTC with each leap spread over a published window, such as 24 hours linear from noon to noon, so time never repeats or skips. Near a leap the two differ by up to a second. A source on a different timescale from its clock is faulty near a leap. Clocks whose readings are compared (G9–G12) share one timescale. Trusted.

A2. **Quorum of correct sources.** In every sync the clock uses, at least three sources answer, and at most `f` of the `n` that answered are faulty, with `2f < n`: the correct sources are a majority. A source is correct iff every timestamp it sends lies within its declared root distance of `τ` at the instant it was taken. The count is detectable: with one or two answers the sync fails with `TooFewAnswers`, and with none as E11 says. The majority is trusted, and detectable in part: if no point is covered by more than half the source intervals, the correct sources are not a majority, and the sync fails with `Disagree`. Sources reporting leap indicator 3, stratum 0 or 16, or a kiss code are excluded before counting.

A3. **Causality.** A request is received by the server no earlier than it is sent. The reply is sent no earlier than the request is received, and received no earlier than it is sent. Delay is otherwise unbounded and may be asymmetric. Trusted. Detectable in part: a sample whose implied interval is empty is discarded.

A4. **Authentic, fresh replies.** A reply accepted for a request was produced by the intended server for that request. For NTS sources this rests on the NTS-KE handshake and the AEAD over the unique identifier. For plain NTP it rests only on the origin timestamp, so a plain source reachable by an attacker counts toward `f`. Trusted for the cryptography. Detectable for mismatched, duplicated or failed-authentication replies, which are discarded.

A5. **Drift bound.** The source `m : Instant → ℤ` that the clock ages its samples on, `TimeSource::unslewed`, is non-decreasing and, for instants `a ≤ b` in one clock, `(1 − ρ)(τ b − τ a) ≤ m b − m a ≤ (1 + ρ)(τ b − τ a)` for `ρ` = 500 ppm, which isn't configurable. No time service adjusts it. A pause no source counts (A6) is left out of `τ b − τ a`. The inequality is asked only of instants with no suspend between them: across one the source counts what the kernel adds, which nothing bounds, and the clock faults instead (A6). On Linux it is `CLOCK_MONOTONIC_RAW` plus the time suspended, `CLOCK_BOOTTIME` less `CLOCK_MONOTONIC`, so `ρ` bounds the host's oscillator as the kernel calibrated it at boot, which a time service's frequency correction doesn't improve. A virtual machine whose raw clock is calibrated worse than `ρ` breaks A5. Trusted, as is that every core a thread can run on reads the same time from each source. The clock makes no allowance for cores that disagree: a machine whose cores do is taken to be faulty (E59). Detectable in part. When every pair of samples in the window allows one rate, the measured range, and all of it lies outside what A5 permits, A5 or a sample's bound is broken: the clock faults `Drifted` until the window's samples no longer show it (E43). A sample that doesn't overlap the window faults too. It isn't detected with fewer than two samples, as before the first resync and after the window restarts; when the range is too wide to exclude the limit, its bounds large against the span times the excess; or when the pairs' ranges don't meet, as when the rate varies by more than the bounds allow: at 800 then 900 ppm, with 1 ms bounds and 64 s between samples, the window restarts, and readings can miss actual time until the next sync; an `earliest` past actual time given then lasts until actual time passes it or a reading faults `Regressed` (E47). The evidence is also lost with the older samples, which a step of the system clock past the jump limit drops, and a leap that restarts the window. A host that stays this far out at a steady rate, with no such step or leap, keeps faulting.

A6. **Suspends, steps and pauses.** The clock ages a sample on the unslewed source of A5, and compares the system clock with the monotonic source, `TimeSource::monotonic`, only to notice time that source missed. It never takes actual time from the system clock, so it needs no time service on the host, and needs nothing of one but what this assumption says. The monotonic source is slewed as the system clock is, `CLOCK_BOOTTIME` on Linux, so a slew doesn't show as a move between them.
   - *Suspends.* The platform counts a suspend only as well as it estimates the time slept. Detectable: a suspend changes `TimeSource::monotonic` less `TimeSource::awake`, `CLOCK_BOOTTIME` less `CLOCK_MONOTONIC` on Linux, which nothing else changes, and no sample is read across a change ([suspends](specs/clock.md#suspends)). Trusted: a suspend adds to that difference more than twice the longest time a moment's reads of the two clocks are held apart. One that adds less, or nothing, isn't told, and readings can miss actual time by the time slept without a fault (E56). Off Linux no suspend is told apart from a pause.
   - *Steps.* Whoever steps the system clock moves it against the monotonic source. Detectable: the clock widens its readings by the move up to a limit, and faults `Jumped` past it; a move during a sync widens that sync's sample, or fails the sync. It can't tell a step from a pause, so it treats both alike, and a step costs width or a fault, never a wrong reading, unless it hides a pause.
   - *Pauses.* A pause is time no monotonic source counts, as when a virtual machine is paused or migrated. Trusted: where one falls between a sample and a reading, by the reading the system clock has moved ahead of the monotonic source by at least the actual time passed, pause included, less the unslewed time counted and the drift allowance, which is what a bound grows by over that span (`Drift::grown` of its unslewed time). The same is trusted between a request and the moment the sync stores its sample, where the allowance is the drift limit. Then the move shows and is widened for, or faults. An exchange's T4 is counted on the unslewed source, so a pause during the exchange leaves it short by no more than the pause, which the widening covers. Two things break this, both known limitations, and `latest` can then fall short of actual time without a fault. The system clock misses the pause too, as a guest's does until its host, or a time service, steps it right; one that slews it right moves the monotonic source with it, so the pause never shows (E58). Or the system clock is moved back over the same span (E39). Where a time service corrects the monotonic source's frequency, so that it counts actual time, the difference between the two sources is the unslewed clock's own shortfall, so a step back can hide a pause even within the allowance. A `latest` too small breaks G2 for uses 1, 2 and 3.

A7. **Leap knowledge.** On UTC, the clock learns of a leap from the leap indicator of the servers it syncs with, on the last day of the month. A leap can occur at any month end and can be an insertion or a deletion. For a leap to be handled, a clock must have synced with servers announcing it before its readings or actual time reach the month's last second. Trusted. A clock that hasn't doesn't fault: its readings across the leap can be a second off, a wait on it can resolve early, and an `earliest` it gave from them lasts as in E47 (E28, E48).

A8. **Era anchor.** When a request is sent, the system clock is within 2³¹ s, about 68 years, of each time the server stamps on its reply. The clock puts the 32-bit NTP seconds field in the era nearest the system clock. Trusted. A wrong era isn't detected: every reply is resolved against the same system clock, so the sources agree on a time 2³² s, about 136 years, out. A host that starts at 1970 for want of a hardware clock meets this until 2038-01-19.

A9. **Range.** `NANOS_MIN ≤ τ t ≤ NANOS_MAX` at every instant the clock is used. Trusted.

A10. **Scheduling.** The process runs, and the executor polls a woken future within slack `σ`. Trusted. Used only for progress (G5).

A11. **Steady rate.** The clock measures its drift allowance from its window, which assumes two things of the unslewed source's rate beyond A5. *Steady across the window*: between the window's samples, `m` runs at one rate `ν` against actual time. For the instants `a`, `b` at which any two samples were taken, `(τ b − τ a) − (m b − m a) = ν · (m b − m a)`. A steady line needn't pass through whole nanoseconds, so here `τ` is read more finely than `ℤ`, as the Lean statement reads it in units of `1/q` ns. *Within the floor during a read*: the `baseline` is the unslewed span from the window's oldest sample to its newest. Over that much unslewed time past the newest sample, the rate stays within 20 ppm (`FLOOR_PPB`) of `ν`. For a read at unslewed time `e` past the newest sample, let `e′ = min(e, baseline)` and let `d` be the actual time that passes while `m` counts `e′`. Then `|(d − e′) − ν · e′| ≤ 20 ppm · e′`. Past the baseline, A5 alone bounds the rate. A window that can't measure has no baseline, and A5 alone covers it.

A violation can make a reading miss actual time without a fault (E40). A rate that changes within the window can put the measured range off the actual rate, and one that wanders past the floor during a read outgrows the allowance. Trusted. Detectable in part, and only after the fact. When the next sample doesn't overlap the window, that resync faults `Drifted`, restarts the window and returns the allowance to the drift limit, unless the window with it measures past A5's limit, which keeps it (E43). Readings taken before it may already have missed. A miss too small to take the next sample off the window isn't seen. The jump check doesn't see a rate change: it compares the system clock with the monotonic source, not the unslewed one.

| Guarantee | Assumptions |
| --- | --- |
| G1 | none |
| G2 | A1–A9, A11 |
| G3 | A1–A9, A11 |
| G4 | A1–A9, A11 |
| G5 | A1–A11 |
| G6 | none |
| G7 | none |
| G8 | none |
| G9 | A1–A9 and A11 on both clocks, one timescale |
| G10 | A1–A9 and A11 on both clocks, one timescale |
| G11 | A1–A9 and A11 on both clocks, one timescale |
| G12 | A1–A9 and A11 on both clocks, one timescale |
| G13 | none |
| G14 | none |
| G15 | none |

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

E10. **Long time since sync.** Width grows by up to `2ρ` per unit of elapsed time, and the reading stays `Ok` and wide until it passes the cap of G15, then `Err`. Tests G2, G15.

E11. **Zero sources.** None configured, or none answers. `Err`. Tests G13, G14.

E12. **One or two sources.** A2 cannot hold, even when every source is correct. The sync fails with `TooFewAnswers`. Tests G13, G14.

E13. **No correct majority, `2f ≥ n`.** A2 does not hold. Its check may fail the sync with `Disagree`, but whenever more than half the source intervals cover some point, faulty ones alone or with correct ones, the result can miss `τ`, and the clock cannot tell. Tests G13.

E14. **Three sources, some disjoint.** Pairwise disjoint: no point is covered by two, and the sync fails with `Disagree`. Two overlapping and one apart: the result is where the two overlap, containing `τ` when they are correct, and the third is named a falseticker. One overlapping two that don't overlap each other: the result runs from the lowest point two cover to the highest, across the gap, and no source is named a falseticker. Tests G2, G13.

E15. **Intervals touching at one point.** Source intervals `[a, b]` and `[b, c]` overlap at `b`. Intervals are closed; ties sort starts before ends. Treating them as half-open excludes `b` and can fault wrongly or drop `τ`. Tests G2.

E16. **All delay on one leg.** The whole round trip is outbound, or the whole is inbound. `τ` sits at an end of the sample's interval. The interval must include both ends. Tests G2.

E17. **Empty sample interval.** The server's reported processing time exceeds the measured round trip. The sample is discarded, not clamped. Tests G1, G2 under A3.

E18. **Mismatched or replayed reply.** The origin timestamp or NTS unique identifier does not match an outstanding request. Discarded. Tests G2 under A4.

E19. **Unsynchronized source.** Leap indicator 3, stratum 0 or 16, or a kiss code. Excluded before counting. Tests G2 under A2.

E20. **System clock stepped during `now`.** Forward or back. A step within the jump limit widens the reading and one past it faults `Jumped`; neither moves it off actual time. Tests G2, G13.

E21. **System clock stepped during `wait`.** A forward step must not resolve the wait early. A step past the jump limit ends it with `Jumped` if it reads before the next sync. A smaller one doesn't delay it past G5's bound, `W` being the width with the step in it. Tests G4, G5, G13.

E22. **Suspend across a wait's target.** The machine suspends before `u` and resumes after. The wait ends with the fault if it reads before the clock has measured again; if the clock has, it resolves `Ok` once `earliest` is past `u`. Tests G4, G13.

E23. **Reading right after resume.** The clock faults `Unsynchronized` until its next sync. Tests G2, G13.

E25. **Inserted leap second, UTC.** From when a reading's `latest` reaches the month's last second, `now` faults until a sync certain to have begun after the leap, so no reading is given across the second Unix time repeats, and G3, G7, G8 and G11 hold through it: G7 and G8 rest on no assumption, and G3 and G11 need A7 across the leap. A sync that may span the leap, or fall in the last second, takes no sample and fails `Unsynchronized`. [A sync](specs/clock.md#a-sync) says how it tells and how long readings fault. Tests G2, G13, and G11 across the repeated second.

E26. **Deleted leap second, UTC.** Same as E25 with the opposite sign: the clock faults across the skipped second, which is the month's last. Tests G2, G13.

E27. **Leap at an unusual month end.** A leap at the end of a month other than June or December. Handled the same way. Tests A7.

E28. **Missed leap announcement.** Too few sources announce a leap, or no sync hears them before the clock's readings or actual time reach the month's last second, as for a clock built in an inserted leap's repeated second once servers have stopped announcing it. The clock doesn't know to fault, and a reading across the leap can be off by a second. Tests G2 under A7.

E29. **Source on the other timescale.** A smearing source used by a UTC clock, or a UTC source used by a smeared clock, is off by up to one second near a leap. It counts as faulty. Tests G2 under A1, A2.

E30. **NTP era rollover.** Timestamps after 2036-02-07 wrap the 32-bit seconds field. They resolve to the era nearest the system clock. Tests G2 under A8.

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

E42. **Slew.** A time service corrects a 100 ms offset at boot by slewing `CLOCK_BOOTTIME` with the system clock at 83,333 ppm for 1.2 s, far past `ρ`. The jump check sees no jump, and the sample ages on the unslewed source, so the reading still brackets. Aged on the slewed clock, it would miss by about 89 ms without a fault. Tests G2 under A5.

E43. **Rate past the limit.** The unslewed clock runs 800 ppm fast, past `ρ`, and two samples 64 s apart with 1 ms bounds don't overlap. The range they measure lies wholly past the limit, so the window keeps both instead of restarting, and `now` and the resync fault `Drifted`; a restart would read from the fresh sample alone, grown at `ρ`, and miss actual time. Once the clock is back within `ρ`, the samples' ranges stop meeting, the window restarts and the clock reads again, unless the new reading ends short of the floor (E46). A host still past `ρ` escapes the fault the same way when its rate varies, 800 then 900 ppm, and also when a step of its system clock or a leap drops the older samples; readings can then miss actual time until the next sync, and an `earliest` past actual time lasts as in E47. Tests G13 under A5.

E44. **Pause between syncs.** The clocks miss a pause between two syncs. The system clock keeps counting through it, so the jump check widens the older sample, but the pause is also actual time the unslewed clock didn't count: a pause long against the span between the samples and their bounds measures past `ρ`, and the clock faults `Drifted` until the window's samples no longer show it. So does a single older sample that a new one disagrees with, which can't tell a wrong sample from a wrong clock. Tests G13.

E45. **`earliest` steps back underneath.** A resync drops a sample from the window or raises the drift allowance, or a small step of the system clock widens the reading, so the raw `earliest` falls below one already given. The clock gives the earlier `earliest` again. Tests G7.

E46. **A reading short of the floor.** A sample half a second behind restarts the window. The new reading ends before an `earliest` already given: `Regressed`, until the reading's own `earliest` reaches the floor. A `latest` past the floor isn't enough, and a `status()` neither raises the floor nor keeps the fault. Tests G7, G13.

E47. **A wrong `earliest` carried forward.** A reading whose `earliest` is past actual time raises the floor, the error ends, and later `latest`s are still past the floor. Their `earliest` stays wrong until actual time passes it, and nothing faults. A later raw reading that ends short of the floor is caught only if `now` reads it: after a resync behind the floor, with no `now` until `latest` has passed it, the next one is `Ok` with `earliest` at the floor, since `status()` keeps no fault. Tests G2.

E48. **A leap announced in its last second.** A reading is given just before the month ends, and the next sync is the first to announce an inserted leap. The sync takes no sample and fails `Unsynchronized`, and the clock faults from then until a sync certain to have begun after the leap. A7 didn't hold, since actual time had reached the month's last second. If that reading had too, a wait resolved on it, on this clock or another, can be passed by a stamp in the repeat. Tests G7, G8, G13, E25.

E55. **A suspend the kernel counts short.** The host sleeps 8 hours and the kernel, by a drifted RTC, puts the sleep 1.44 s short. The system clock and `CLOCK_BOOTTIME` both miss that much, so the jump check sees nothing, and an older sample would leave readings behind actual time. The time suspended has changed, so the clock faults until a sync after it. Tests G2, G13 under A6.

E56. **A suspend too short to show.** The kernel times a sleep by an RTC that counts whole seconds and adds nothing for one under a second. Neither the time suspended nor the system clock moves, so nothing is told, and readings are behind actual time by the sleep, less their bound, for as long as E58 says of a pause. A known limitation of A6. Tests G2 under A6.

E58. **A pause no clock counts.** A virtual machine is paused for 200 ms, as in a live migration. Every clock in the guest stops with it, the system clock among them, so nothing moves against anything. Readings are behind actual time by the pause, less their bound, until syncs put them right. A fresh sample that doesn't overlap the older ones, as after 200 ms with 10 ms bounds, fails that sync with `Drifted` and restarts the window, and readings are right from then. With only one older sample, both are kept and `now` faults `Drifted` until the sync after. A pause small enough that the fresh sample still overlaps the older ones doesn't restart the window, and readings stay behind while those samples bound them: with 10 ms bounds, 23 ms can leave `latest` over 6 ms short after the next sync. If a time service steps the system clock right first, the step shows and is widened for, or faults. If it slews the clock right, the monotonic source moves with it and nothing shows: the system clock is then right and readings are still behind. A known limitation of A6. Tests G2 under A6.

E59. **Cores that disagree, seen on one development machine.** On that PC, 16 of 24 cores read the counter about 9.1 µs behind the other 8, on Windows and at times in a Linux virtual machine on it. The cause isn't known; its firmware is suspected. The clock makes no allowance for it, and is sound where cores agree, as A5 trusts. Off Linux it only keeps `Instant` from going back. On such a machine elapsed time can be wrong by up to about the disagreement, and on Linux by up to about twice that: a thread that changes cores between the reads of `CLOCK_BOOTTIME` and `CLOCK_MONOTONIC` can add it once more to the time suspended, which is kept at its highest. A reading then misses actual time, without a fault, only where actual time was already that close to an end of it. On Linux, a thread that changes cores between two reads of one moment can also read as a suspend: a call to `now` faults once, and a sync fails or leaves readings faulting until the next. No server has been measured ([#97](https://github.com/dzong-labs/bounded-clock/issues/97)). Tests G2 under A5.

E60. **A pause during a sync.** A server stamps its reply, and 50 ms then pass that the system clock counts and the monotonic sources don't, before the sample is stored. The sync compares the two clocks from the request to that moment, sees a 50 ms jump and fails `Jumped`, taking no sample; the older samples fault `Jumped` too, until a later sync. A pause of 5 ms instead widens the sample by 5 ms, and the reading holds actual time. A pause before the server's stamp is caught the same way. Tests G2, G13 under A6.

## Non-guarantees

- No reading says anything about instants after its call returns. The caller owns the gap between reading and action, including pauses.
- No accuracy beyond the cap of G15.
- `latest` is not monotone. It can shrink after a sync.
- `earliest` is monotone only within one clock (G7), not across clocks, processes, restarts or machines.
- No unique stamps. Two writers can get equal `latest` values; ties are the caller's to break.
- Overlapping readings imply no order.
- An `Err` carries no information about time. After an `Err`, a moment's status is unknown.
- A wait may resolve `Ok` arbitrarily late beyond G5's conditions. Late is safe.
- No progress when sources are unreachable.
- On UTC, no reading across a leap second. The clock faults instead, from when a leap may lie within a reading until a sync certain to have begun after it.
- No conversion between timescales. Readings from clocks on different timescales can't be compared near a leap.
- The clock never sets the system clock, and never takes actual time from it. It reads it only to notice a jump (A6).
- Nothing holds when a trusted assumption fails undetected: more than `f` consistent liars, an uncounted pause, a suspend too short to show, drift outside `ρ`, cores that disagree about the time, and a rate that wanders past the floor. An `earliest` already given stays in later readings after the failure ends (E47).
- Snapshot safety covers only writes that start after the moment has passed. Writes in flight before that are the store's concern, handled by commit-wait.
