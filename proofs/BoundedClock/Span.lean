/-!
# Spans

Actual time is a count of nanoseconds. A clock never knows it, only a span
that contains it. Soundness — a span containing actual time — is never
assumed globally: each theorem takes it as a hypothesis, so what a proof
rests on is visible in its statement.
-/

namespace BoundedClock

/-- One reading of a clock: actual time lies from `earliest` to `latest`, both included. -/
structure Span where
  earliest : Nat
  latest : Nat
  deriving Repr, DecidableEq

/-- The span contains actual time `t`. -/
def Span.Brackets (s : Span) (t : Nat) : Prop :=
  s.earliest ≤ t ∧ t ≤ s.latest

/-- `MAX_BOUND` in `wall.rs`. -/
def maxBound : Nat := 1000000000

/-- G15: half the width, rounded down, is at most `MAX_BOUND`. A span's
`latest` short of its `earliest` would pass too, so G15 is read with G1. -/
def Span.Capped (s : Span) : Prop :=
  (s.latest - s.earliest) / 2 ≤ maxBound

end BoundedClock
