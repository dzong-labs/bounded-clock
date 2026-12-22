# Proofs

Lean 4 proofs of what a reading promises, written against a model of the clock rather than the Rust itself. Each theorem states what it assumes as hypotheses, so what a proof rests on is visible in its statement.

| File | Proves |
|------|--------|
| `Span.lean` | A reading is a span `{ earliest, latest }` of nanoseconds; it brackets actual time `t` when `earliest ≤ t ≤ latest`. |
| `Wait.lean` | A wait ends only on a reading whose `earliest` is past `until`, and ends if any reading's does. |
| `Meet.lean` | `wall::meet` over `i128` ends: ranges that each contain actual time meet, and where they meet contains it; they meet exactly when some time lies in all of them. Any test of the ends that every range passes, where they meet passes. |
| `Ntp.lean` | One NTP exchange: `measure`'s range contains the actual offset when the server is within the root distance and precision it claims, counting the nanosecond `from_ntp` floors away. Truncating the round trip's half, as it did before #18, can miss by 1 ns. `from_ntp` resolves any stamp within `2^31 + 1` s of the client's wall clock, so the bound's cast to `u64` never saturates. |
| `Select.lean` | One sync's answers to one interval, over `select` and `holds_a_majority_point` modelled by hand. For every sorted order of the edges, the interval runs from the lowest to the highest point a majority of ranges cover, and there is none only when no point is covered by a majority. When the honest answers are a majority, it contains actual time and none of them is named a falseticker, also on `Ntp.lean`'s scale. Some range covers both ends of the interval, and the running count never goes below zero. Sorting a high edge before a low one at a tie can lose the interval. |
| `Sample.lean` | `sample_between`: the sample built from `select`'s interval contains every offset the interval does exactly when neither end is more than `u64::MAX` from the clamped middle, which holds whenever one answer's range holds both ends. Any interval wider than twice `u64::MAX`, or any point more than `u64::MAX` past the `i64` range, loses an end to the saturated bound. |
| `Vote.lean` | `vote` and the falsetickers `agree` names, over `select`'s model. Fewer than three answers fail with `TooFewAnswers`; otherwise the vote fails with `Disagree` exactly when no point is covered by a majority. The sample contains every point a majority covers, so when the honest answers are a majority it contains actual time, also on `Ntp.lean`'s scale. No honest answer is flagged a falseticker, leaps are heeded exactly from truetickers, and `agree` names exactly the answers flagged false. |
| `Drift.lean` | A5 and the drift allowance: A5 bounds drift per unit of actual time, so over monotonic time the bound grows at `MAX_DRIFT_PPB`, `ρ / (1 − ρ)` rounded up, and under A5 actual time moves from monotonic time by no more than `drift`; `Drift::grown` at the drift limit is at least `drift`, and never shrinks as elapsed time grows. |
| `Aged.lean` | `Answer::aged`: an answer's range, moved to a later moment, still holds actual time under A5, and its bound never shrinks, grows by no more than `drift` and saturates at `u64::MAX`, where it covers every `i64` offset. Growing by 500 ppm of monotonic time, as before #48, can miss by a nanosecond. |
| `Taken.lean` | `Taken::range`: a stored sample, read at any later moment, holds actual time when its range held it at its moment, the monotonic clock's count is within `grown` of the actual time it counted, and A6 holds: each moment read its system clock within its uncertainty of its monotonic midpoint, and a pause shows in the system clock's jump. A6 includes its known limitation: across a span that holds a pause, the system clock moves back by no more than the drift allowance. That covers steps either way, pauses and every saturation. A5 itself suffices for the count. `step_back_hides_pause` documents the limitation: a larger move back hides the pause. |
| `Measured.lean` | `Drift::of` and `Drift::grown`: each pair of samples' rate range holds the actual rate between them, and when the rate is steady across the window the measured range holds it. The allowance is at least the floor and never exceeds `MAX_DRIFT_PPB`. When the monotonic clock's rate over the baseline stays within the floor of the window's, and A5 holds past it, its count is within `grown` of the actual time it counted, which is what `Taken.lean` assumes, so `range_contains_measured` reads actual time off a measured window. A rate past the floor can miss. |
| `Now.lean` | `Sampled::now`: where the window's ranges meet, clamped into `u64` by `spanning`, holds actual time when every range that doesn't fault does, since actual time is a `Nanos`; with `Measured.lean`, when each sample held actual time at its moment and rests on A5, A6 and A11 since. Its reading is well formed. |
| `Bracket.lean` | G1 and G2 end to end for a clock synced over NTP or NTS: from the honest answers of each sync, through `measure`, `Answer::aged`, `vote`, `Taken::range` and `Sampled::now`, to `Guarantees.Bracketed` for the call. |
| `Guarantees.lean` | What a model of the code must prove, `Meets`, and the guarantees of `docs/assume-guarantee.md` that follow from it with no code in sight: verdicts, waits, consistency, ordering, commit-wait, the check on a stamp from another machine and lease exclusion. |

## Build

Install [elan](https://github.com/leanprover/elan), which installs the Lean version `lean-toolchain` names, then:

```sh
cd proofs
lake build --wfail
```

`--wfail` turns warnings into errors, so a `sorry` fails the build. CI also audits each theorem's axioms and fails on any beyond `propext`, `Classical.choice` and `Quot.sound`.

## Kani

A model written by hand can drift from the code. [Kani](https://github.com/model-checking/kani) checks that the Rust matches it for every input up to a small size. The harnesses sit beside the code under `#[cfg(kani)]`:

| Harness | Checks |
|---------|--------|
| `select.rs` | For one to five ranges, in every order their ends can take, `select` returns the lowest and highest points a majority covers, or `None` when no point is covered, as `select_some` and `select_none` state. `holds_a_majority_point` equals `holdsAMajorityPoint`. For three answers, `vote` fails with `Disagree` only when no point is covered by a majority, as `vote_disagree_iff` states; otherwise its sample covers every point a majority covers, as `vote_covers` states, and some answer is a trueticker. The flags and leaps are left to proptests: checking the flags doubles the run, and sorting the leaps, a list of symbolic length, takes past fifteen minutes. |
| `packet.rs` | For elapsed times of 0, 1 ns, 3,998,000 ns, 64 s and `u64::MAX` ns, and offsets, bounds, wall clocks and actual times within 128 ns of zero or the ends of their ranges, `aged` holds actual time whenever the answer's range held it, the monotonic clock kept within A5 and the actual offset fits an `i64`, as `aged_contains` states; its bound never shrinks and grows by no more than `drift`, as `aged_grows` states. A symbolic elapsed time, or free 64-bit inputs, take past five minutes. |
| `wall.rs` | For monotonic elapsed times of 0, 1 ns, 64 s and `u64::MAX` ns at the drift limit, and 64 s past a measured baseline of 32 s, `Taken::range` equals the model `range_contains` is proved over: for offsets, bounds, wall clocks and uncertainties within 128 ns of zero or the ends of their ranges, and a system clock within 128 ns of either end of the jump limit, of no jump, or of the ends of its range. Asserting the containment itself, over A6's terms, takes minutes a harness, as the drift allowance, the pause and both uncertainties meet at their edges; the proof covers it. |
| `wall.rs`, drift | `Drift::of` equals the model `measure_contains` is proved over for one sample, two at one moment, and two 1 ns apart near the ends of their fields' ranges, and for two samples a poll apart within a byte of exact; its allowance never exceeds `MAX_DRIFT_PPB`. `Drift::grown` equals the model at the floor and the drift limit, for elapsed times near 0, a 32 s baseline and `u64::MAX` ns, and never shrinks over the next 255 ns. Three samples, or two near the ends of their ranges a poll or more apart, take from 45 s to two minutes a harness; proptests check longer windows. |
| `wall.rs`, reading | `meet` equals the model for up to three ranges whose ends lie near zero, `u64::MAX` or the ends `Taken::range` can reach, and `spanning` equals it for ends near zero and `u64::MAX` and widths near zero and twice `MAX_BOUND`. |
| `packet.rs`, stamps | `from_ntp` resolves any stamp within `2^31 + 1` s of a wall clock near zero or `u64::MAX`, as `fromNtp_near` states. `measure` itself takes past ten minutes even with only its stamps symbolic; a proptest checks `bound_fits` on replies with the widest claims and stamps at the era's edge. |

CI runs `cargo kani` when any Rust code or the build settings change; [CONTRIBUTING.md](../CONTRIBUTING.md#proofs) gives the command that runs it locally.
