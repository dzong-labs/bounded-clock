# Proofs

Lean 4 proofs of what a reading promises, written against a model of the clock rather than the Rust itself. Each theorem states what it assumes as hypotheses, so what a proof rests on is visible in its statement.

| File | Proves |
|------|--------|
| `Span.lean` | A reading is a span `{ earliest, latest }` of nanoseconds; it brackets actual time `t` when `earliest ≤ t ≤ latest`. |
| `Ordering.lean` | A reading taken after a wait past `a.latest` has a later `latest`, on any clock that brackets actual time. |
| `Wait.lean` | A wait ends only on a reading whose `earliest` is past `until`, and ends if any reading's does. |
| `Meet.lean` | Spans that each contain actual time meet, and where they meet contains it; they meet exactly when some time lies in all of them. |
| `Behind.lean` | A timestamp past an observer's `latest`, from a writer that waited past it, means the observer's reading misses actual time. |
| `Ntp.lean` | One NTP exchange: `measure`'s range contains the actual offset when the server is within the root distance and precision it claims, counting the nanosecond `from_ntp` floors away. Truncating the round trip's half, as it did before #18, can miss by 1 ns. |

## Build

Install [elan](https://github.com/leanprover/elan), which installs the Lean version `lean-toolchain` names, then:

```sh
cd proofs
lake build --wfail
```

`--wfail` turns warnings into errors, so a `sorry` fails the build. CI also audits each theorem's axioms and fails on any beyond `propext`, `Classical.choice` and `Quot.sound`.
