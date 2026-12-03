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
- `boundUp_contains` and `bound_misses`: one NTP exchange's RFC 5905 bound contains the true offset once the round trip's half rounds up; as `measure` writes it, it can miss by 1 ns.

## Found, not yet fixed

1. `measure` in `src/ntp/packet.rs` rounds the offset and the round trip's half toward zero, and their errors add: the bound can miss the true offset by 1 ns. `bound_misses` gives the exchange, timestamps 5, 10, 10 and 6. The fix rounds the half up, `(round_trip + 1) / 2`, with that exchange as a regression test.
2. `short()` floors the server's root delay and dispersion, and `from_ntp` floors the server's timestamps' fractions. Each can lose up to 1 ns that the bound doesn't cover. Model both in `Ntp.lean`, then round up wherever the result feeds a bound.
3. The spec says actual time is "certainly past `earliest`", but the code's ranges are inclusive, `center ± bound`, so actual time can equal `earliest`. The guarantee holds, since `wait` requires `earliest > until` strictly. The spec should say "at or past `earliest`".

## Next, in order

Items 1 to 5, chained into `ordering`, prove end to end that a reading never misses actual time.

1. `select` and `agree` (`ntp/select.rs`, `ntp/mod.rs`): the interval runs from the lowest to the highest point a majority of ranges cover, so if the honest servers are a majority of the answers, it contains actual time; and a range holding no point a majority covers is a falseticker, so no honest server is named one.
2. `sample_between` (`ntp/select.rs`): the sample built from the interval, its midpoint and half-width, contains every offset the interval contains, `clamp_i64` included.
3. `Answer::aged` (`ntp/packet.rs`): `wall + offset − monotonic` stays the same, so aging never moves actual time, and the bound only grows, by drift.
4. `Taken::range` (`wall.rs`): if the monotonic clock's rate error stays within the drift allowance, the range read at any later moment contains actual time, including the widening `step` adds for a system-clock step up to `MAX_STEP`. The hardest proof here.
5. Drift (`wall.rs`): the allowance never exceeds 500 ppm, `grown` never shrinks as elapsed time grows, and the rate range `measure` computes from each pair of samples contains the true rate. Reuses `meet_brackets`.
6. Saturation: no saturating add or clamp on a bound excludes actual time. `spanning` raises a negative low end to 0 and caps a high end at `u64::MAX`, which narrows the span; that's sound only because actual time lies between them.
7. `Carry` (`wall.rs`, the Linux path): `at(now)` never increases as `now` does, and a step's size isn't reduced before the second drop, over any sequence of `next` calls.
8. Calendar: `days_from_civil` and `civil_from_days` are inverses over the supported range; `end_of_month` gives the next month's start, across year ends and in February of leap and common years, 2000 and 2100 included; `leap_at` guards an inserted leap at month end and a deleted one a second before.
9. `Sampled::take` past a leap: the window is replaced, and the result is `Drifted` exactly when the old ranges, widened by one second, don't overlap the new sample.

## Lower priority

The fuzz targets already cover these, so a proof adds less.

- `to_ntp` and `from_ntp`: `from_ntp(to_ntp(x), near) = x` whenever `x` is within about 68 years of `near`.
- NTS field lengths: a multiple of 4, at least the body plus 4, and `None` exactly when the field wouldn't fit in a `u16`.
- The cookie cap: a sealed request with at most 8 cookies of at most 1,024 bytes is at most 9,216 bytes, and a reply refilling them fits in `MAX_REPLY`.
- `share`: the shares handed to every address add up to no more than the time left.
- `Schedule`: the poll stays within `[MIN_POLL, MAX_POLL]`, and a hold never exceeds `MAX_HOLD`, whatever kisses and answers arrive.

## Better with another tool

`Lookups` counts threads per name across concurrent lookups. That's concurrency, which a model checker such as TLA+ or Rust's `loom` fits better than Lean.
