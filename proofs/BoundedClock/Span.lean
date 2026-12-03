/-!
# Spans

True time is a count of nanoseconds. A clock never knows it, only a span
that contains it. Soundness — a span containing true time — is never
assumed globally: each theorem takes it as a hypothesis, so what a proof
rests on is visible in its statement.
-/

namespace BoundedClock

/-- One reading of a clock: true time lies from `earliest` to `latest`, both included. -/
structure Span where
  earliest : Nat
  latest : Nat
  deriving Repr, DecidableEq

/-- The span contains true time `t`. -/
def Span.Brackets (s : Span) (t : Nat) : Prop :=
  s.earliest ≤ t ∧ t ≤ s.latest

end BoundedClock
