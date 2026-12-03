---
title: Proofs roadmap
type: note
summary: The Lean proofs under proofs/ cover the reading's span, ordering, waits, meet, behind and one NTP exchange; what remains is the chain from an NTP answer to a reading, then drift, carry and the calendar.
status: evolving
---

# Proofs roadmap

## Where it stands

`proofs/` is a Lean 4 project that proves what a reading promises against a model of the clock. Each theorem takes what it assumes as hypotheses. CI builds it with `--wfail`, so a `sorry` fails, and audits each theorem's axioms, failing on any beyond `propext`, `Classical.choice` and `Quot.sound`.

Proven:

- `Span`: a reading is `{ earliest, latest }`, and it brackets actual time `t` when `earliest ≤ t ≤ latest`.
- `ordering`: a reading taken after a wait past `a.latest` has a later `latest`, on any clock that brackets actual time.
- `wait_sound` and `wait_ends`: a wait ends only on a reading whose `earliest` is past `until`, and ends if any reading's is.
- `meet_brackets` and `meet_none_iff`: spans that each contain actual time meet, and where they meet contains it; they meet exactly when some time lies in all of them.
- `behind_unsound`: a timestamp past an observer's `latest`, from a writer that waited past it, means the observer's reading misses actual time.
- `measure_contains`: one NTP exchange's range, `offset ± bound` as `measure` in `ntp/packet.rs` computes it, contains the actual offset, to any fraction of a nanosecond, when the server is within the root distance and precision it claims. Without the nanosecond `from_ntp` floors away, the proof fails. `truncated_misses` shows the bound before #18, which truncated the round trip's half, could miss by 1 ns.

## Next, in order

Start at item 1. Items 1 to 5, chained into `ordering`, prove end to end that a reading never misses actual time.

1. `select` and `agree` (`ntp/select.rs`, `ntp/mod.rs`): the interval runs from the lowest to the highest point a majority of ranges cover, so if the honest servers are a majority of the answers, it contains actual time; and a range holding no point a majority covers is a falseticker, so no honest server is named one.
2. `sample_between` (`ntp/select.rs`): the sample built from the interval, its midpoint and half-width, contains every offset the interval contains, `clamp_i64` included.
3. `Answer::aged` (`ntp/packet.rs`): `wall + offset − monotonic` stays the same, so aging never moves actual time, and the bound only grows, by drift.
4. `Taken::range` (`wall.rs`): if the monotonic clock's rate error stays within the drift allowance, the range read at any later moment contains actual time, including the widening `step` adds for a system-clock step up to `MAX_STEP`. The hardest proof here.
5. Drift (`wall.rs`): the allowance never exceeds 500 ppm, `grown` never shrinks as elapsed time grows, and the rate range `measure` in `wall.rs` computes from each pair of samples contains the actual rate. Reuses `meet_brackets`.
6. Saturation: no saturating add or clamp on a bound excludes actual time; `measure` saturates its bound at `u64::MAX` and refuses an offset outside `i64`. `spanning` raises a negative low end to 0 and caps a high end at `u64::MAX`, which narrows the span; that's sound only because actual time lies between them.
7. `Carry` (`wall.rs`, the Linux path): `at(now)` never increases as `now` does, and a step's size isn't reduced before the second drop, over any sequence of `next` calls.
8. Calendar (`ntp/leap.rs`): the `civil_from_days` and `days_from_civil` steps inlined in `end_of_month` are inverses over the supported range; `end_of_month` gives the next month's start, across year ends and in February of leap and common years, 2000 and 2100 included; `leap_at` guards an inserted leap at month end and a deleted one a second before.
9. `Sampled::take` (`wall.rs`) past a leap: the window is replaced, and the result is `Drifted` exactly when the old ranges, widened by one second, don't overlap the new sample.

## Lower priority

The fuzz targets already cover these, so a proof adds less.

- `to_ntp` and `from_ntp`: `from_ntp(to_ntp(x), near) = x` whenever `x` is within about 68 years of `near`.
- NTS field lengths: a multiple of 4, at least the body plus 4, and `None` exactly when the field wouldn't fit in a `u16`.
- The cookie cap: a sealed request with at most 8 cookies of at most 1,024 bytes is at most 9,216 bytes, and a reply refilling them fits in `MAX_REPLY`.
- `share`: the shares handed to every address add up to no more than the time left.
- `Schedule`: the poll stays within `[MIN_POLL, MAX_POLL]`, and a hold never exceeds `MAX_HOLD`, whatever kisses and answers arrive.

## Better with another tool

`Lookups` counts threads per name across concurrent lookups. That's concurrency, which a model checker such as TLA+ or Rust's `loom` fits better than Lean.
