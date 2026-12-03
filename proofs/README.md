# Proofs

Lean 4 proofs of what a reading promises, written against a model of the clock rather than the Rust itself. Each theorem states what it assumes as hypotheses, so what a proof rests on is visible in its statement.

| File | Proves |
|------|--------|
| `Span.lean` | A reading is a span `{ earliest, latest }` of nanoseconds; it brackets actual time `t` when `earliest ≤ t ≤ latest`. |
| `Wait.lean` | A wait ends only on a reading whose `earliest` is past `until`, and ends if any reading's does. |
| `Meet.lean` | Spans that each contain actual time meet, and where they meet contains it; they meet exactly when some time lies in all of them. |
| `Ntp.lean` | One NTP exchange: `measure`'s range contains the actual offset when the server is within the root distance and precision it claims, counting the nanosecond `from_ntp` floors away. Truncating the round trip's half, as it did before #18, can miss by 1 ns. |
| `Sample.lean` | `sample_between`: the sample built from `select`'s interval contains every offset the interval does exactly when neither end is more than `u64::MAX` from the clamped middle, which holds whenever one answer's range holds both ends. Any interval wider than twice `u64::MAX`, or any point more than `u64::MAX` past the `i64` range, loses an end to the saturated bound. |
| `Guarantees.lean` | What a model of the code must prove, `Meets`, and the guarantees of `docs/assume-guarantee.md` that follow from it with no code in sight: verdicts, waits, consistency, ordering, commit-wait, the check on a stamp from another machine and lease exclusion. |

## Build

Install [elan](https://github.com/leanprover/elan), which installs the Lean version `lean-toolchain` names, then:

```sh
cd proofs
lake build --wfail
```

`--wfail` turns warnings into errors, so a `sorry` fails the build. CI also audits each theorem's axioms and fails on any beyond `propext`, `Classical.choice` and `Quot.sound`.
