---
title: Proofs roadmap
type: note
summary: The order in which the Lean proofs under proofs/ take on the guarantees in docs/assume-guarantee.md; the bracket, G2, is the one everything else rests on, and its chain from an NTP answer to a reading is still open.
status: evolving
---

# Proofs roadmap

[Assume-guarantee](../assume-guarantee.md) lists what the clock promises (G), what each promise rests on (A), and the edge cases (E) that test each statement. Each item here proves one guarantee, takes its assumptions as hypotheses, and checks its statement against the edge cases listed. G11, commit-wait, is the goal; the rest support it or serve the other uses. A proof that serves no guarantee is a sign a guarantee is missing, or that the proof only restates the code.

## Where it stands

`proofs/` is a Lean 4 project. CI builds it with `--wfail`, so a `sorry` fails, and audits each theorem's axioms, failing on any beyond `propext`, `Classical.choice` and `Quot.sound`.

- `Span`: a reading `{ earliest, latest }` brackets actual time `t` when `earliest ≤ t ≤ latest`, the form G2 takes.
- `wait_sound` and `wait_ends`: a wait over a list of readings resolves only on one past its moment, and does resolve if any is. A step toward `Wait.Resolved` and G5.
- `meet_brackets` and `meet_none_iff`: a step of G2. Ranges that each contain actual time meet, and where they meet contains it.
- `Guarantees`: what a model of the code must prove, `Meets` (G1, G2, and waits that resolve as `wall::wait` does), and G7 as `KeepsEarliest`. From those, with no code in sight: G3 (`passed`, `not_yet`), G4 (`waited`), G8 (`passed_stays_passed`), G9 (`consistent`), G10 (`ordered`), G11 (`commit_wait`, and `behind`, the check on a stamp from another machine) and G12 (`lease_exclusive`). `ordered_calls_may_overlap` shows G10 can't order the calls themselves.
- `measure_contains`: G2's first link. One NTP exchange's range contains the actual offset when the server is within the root distance and precision it claims (A2, A3), to any fraction of a nanosecond.
- `select_contains` and `honest_not_falseticker`: G2's step from one sync's answers to one interval. When the honest answers are a majority, the interval contains actual time and no honest answer is named a falseticker, for every sorted order of the edges. `MajorityHonest` is A2's majority: fewer than half the answers false. `select_contains_scaled` and `honest_not_falseticker_scaled` do the same on `measure_contains`'s scale, an actual offset in units of `1/q` ns. `select_some` and `select_none` pin the interval down: from the lowest to the highest point a majority covers, and none only when no point is. `ends_share_a_range`: some answer's range covers both ends of the interval. `low_count_nonneg` and `high_count_nonneg`: the running count never goes below zero, so the code's `usize` counter never underflows. `holds_iff`: checking a range's low end and the low ends inside it finds a point a majority covers whenever the range holds one. `ties_matter`: sorting a high edge before a low one at a tie loses the interval of E15. The model of `select` and `holds_a_majority_point` is written by hand, because Aeneas can't translate them yet: it fails on the closures and on `Iterator::find`. Kani checks the Rust against `select_some`, `select_none` and `holdsAMajorityPoint` for small inputs, as [proofs/README.md](../../proofs/README.md#kani) says; proptests check longer lists at random.
- `sampleBetween_contains`: G2's link from the selected interval to the sample `vote` returns. The sample contains every offset the interval does when one answer's range holds both ends, and `sampleBetween_contains_iff` gives the exact condition: neither end is more than `u64::MAX` from the clamped middle. `wide_misses` and `clamped_misses` prove that any interval wider than twice `u64::MAX`, or any point more than `u64::MAX` past the `i64` range, loses an end to the saturated bound. `select`'s interval can't be either: each end is covered by a majority of the ranges, two majorities share a range, and that range holds both ends, as `ends_share_a_range` proves.
- `vote_contains` and `honest_trueticker`: G2's step from one sync's answers to the sample `vote` returns. When the honest answers are a majority, `vote` succeeds, its sample contains actual time, and no honest answer is flagged a falseticker; `vote_contains_scaled` does the same on `measure_contains`'s scale. `vote_covers` is the link: the sample contains every point a majority covers, because the range `ends_share_a_range` finds is some answer's `range(sample)`, which is `Sample.OneRangeHolds`. `vote_too_few` and `vote_disagree_iff` give the failures: `TooFewAnswers` below three answers, and otherwise `Disagree` exactly when no point is covered by a majority. `range_wellFormed`: `range(sample)` is always well formed, since the bound is a `u64`. `mem_leaps`: leaps are heeded exactly from truetickers' announcements, for any `heeding_any` that keeps the members of its list. `agree_names` and `named_dishonest`: `agree` names exactly the answers `vote` flags false, and under A2 each is dishonest. A2; E12–E15: one or two answers fail as `TooFewAnswers`, answers with no point a majority covers fail as `Disagree`, and ranges touching at a point overlap there. E11 and E19 end before `vote`: `agree` fails on no answers, and excluded sources never reach it. The model of `vote` is written by hand over `select`'s; Kani checks the Rust against `vote_disagree_iff` and `vote_covers` for three answers, and proptests check longer lists, the flags and the leaps.

- `aged_contains` and `a5_within`: G2's step from an answer to the moment the sync stores its sample. If the answer's range held actual time when its request was sent, and A5 held since, the range `Answer::aged` moves it to holds actual time then, because under A5 actual time moves from monotonic time by no more than `drift`. `aged_grows`: the bound never shrinks and grows by no more than `drift`, saturating safely. `monotonic_rate_misses`: growing by 500 ppm of monotonic time, as before #48, misses by a nanosecond. A5; E35, since A5's bounds are closed. The model is written by hand; Kani and a proptest check the Rust against it, as [proofs/README.md](../../proofs/README.md#kani) says.
- `range_contains` and `range_contains_a5`: G2's step from a stored sample to the moment it's read. If the sample's range held actual time at its moment, the monotonic clock's count is within `grown` of the actual time it counted, and A6 holds, `Taken::range` holds actual time at any later moment. A6 is a hypothesis, not an axiom. Of the actual time between the two moments, the monotonic clock counted part, and a pause passed uncounted. Each moment read the system clock within its uncertainty of its monotonic midpoint, in actual time. The system clock's error changed only by its steps and slew. A6 includes its known limitation: within a span that holds a pause, the system clock moves back by no more than the drift allowance, `grown`. `step_back_hides_pause` documents the limitation: a larger move back hides the pause, and the range misses actual time. `drift_le_grown`: `grown` at the drift limit is at least `drift`, so `a5_within` covers the monotonic clock's count. `ahead_within`: a pause shows in the system clock's jump against the monotonic clock, plus both moments' uncertainty, which is what `step` widens by. `widen_eq`: `step`'s two saturating adds give the jump plus both uncertainties, capped at `u64::MAX`, and the cap still covers any actual time that is a `Nanos`. A step either way with no pause only widens the bound. A5, A6; E20, E23, E35, E39. The model is written by hand; Kani checks the Rust equals it, and a proptest checks readings across pauses and steps.

Kani checks the Rust against the models written by hand: `select` and `holds_a_majority_point` for one to five ranges, `vote` for three answers, and `Answer::aged` and `Taken::range` near the ends of their inputs, as [proofs/README.md](../../proofs/README.md#kani) says. CI runs it on any Rust change. A Kani failure fails `proofs passed`, the check a merge requires.

## Next, in order

Each item gets a Lean proof, a Kani harness checking the Rust against the Lean model, and a proptest.

1. **G2: the bracket, end to end.** The chain from NTP answers to a reading, each step a lemma, ending in `Bracketed`, which `Meets` requires and every guarantee in `Guarantees` rests on:
   1. Drift (`wall.rs`): the measured allowance never exceeds `MAX_DRIFT_PPB`, `grown` never shrinks as elapsed time grows, and the rate range from each pair of samples contains the actual rate. A5; E35.
   2. Meet and saturation (`wall::meet` over the ranges' `i128` ends, `spanning`, and `measure`'s bound at `u64::MAX`): the window's ranges meet where actual time is, and no saturating add or clamp excludes it. E8, E9.
   3. `Carry` (`wall.rs`, the Linux path): `at(now)` never increases as `now` does, and a step isn't forgotten before the kernel's bound drops twice. A6.
2. **G1: well-formed.** `spanning` gives `earliest ≤ latest`, or a fault.
3. **G4 and G6 over `wall::wait`.** It resolves `Ok` only on a reading whose `earliest` is past `until`, strictly (E1), and `Err` on the first fault (E36).
4. **G13 at leap seconds.** The clock faults while a leap may lie within a reading (`may_be_past`), until it syncs after it. A1, A7; E25–E28.
   1. Calendar (`ntp/leap.rs`): the steps inlined in `end_of_month` give the next month's start, across year ends and in February of leap and common years, 2000 and 2100 included; `leap_at` guards an inserted leap at month end and a deleted one a second before.
   2. `Sampled::take` (`wall.rs`) past a leap: the window is replaced, and the result is `Drifted` exactly when the old ranges, widened by one second, don't overlap the new sample.
   3. The open question: does G11, commit-wait, hold across the repeated second of an inserted leap?
5. **G7 and G8: `earliest` never steps back on one clock.** The code doesn't meet G7 yet: when an old, narrow sample leaves the window, `earliest` can step back. It needs a Rust change first, a floor kept with `fetch_max` and reset after a UTC leap, then the proof that the floor never breaks G2. E25, E31, E32.
6. **G14 and G15.** No `Ok` reading before a sync, and the width cap: the Linux path faults when the kernel's bound exceeds `MAX_BOUND`.

## Lower priority

The fuzz targets already cover these, so a proof adds less.

- `to_ntp` and `from_ntp`: `from_ntp(to_ntp(x), near) = x` whenever `x` is within about 68 years of `near`.
- NTS field lengths: a multiple of 4, at least the body plus 4, and `None` exactly when the field wouldn't fit in a `u16`.
- The cookie cap: a sealed request with at most 8 cookies of at most 1,024 bytes is at most 9,216 bytes, and a reply refilling them fits in `MAX_REPLY`.
- `share`: the shares handed to every address add up to no more than the time left.
- `Schedule`: the poll stays within `[MIN_POLL, MAX_POLL]`, and a hold never exceeds `MAX_HOLD`, whatever kisses and answers arrive.

## Better with another tool

`Lookups` counts threads per name across concurrent lookups. That's concurrency, which a model checker such as TLA+ or Rust's `loom` fits better than Lean.
