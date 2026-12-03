/-!
# One NTP exchange (RFC 5905)

The client sends at `t1` and receives at `t4`, by its own wall clock. The
server receives at `t2` and transmits at `t3`, by its clock. All four are
nanoseconds. `ntp.rs` `measure` turns them into an offset and a bound:
true time is the client's wall clock plus `offset`, give or take `bound`.

What the proof assumes, and nothing else:
* true time is the client's wall clock plus `θ`, the offset being measured,
  for the length of the exchange;
* the server's clock is off by `ε` for the length of the exchange, and
  `|ε| ≤ E`, the root distance it claims (`root_delay / 2 + root_dispersion`);
* the request arrives no earlier than it's sent, the reply is sent no
  earlier than the request arrives, and arrives no earlier than it's sent.
-/

namespace BoundedClock.Ntp

/-- Rust's `/ 2` on a signed integer, which rounds toward zero. -/
def half (x : Int) : Int := if 0 ≤ x then x / 2 else -((-x) / 2)

/-- `d` is at most `b` from zero, either way. -/
def Within (d b : Int) : Prop := -b ≤ d ∧ d ≤ b

instance (d b : Int) : Decidable (Within d b) := inferInstanceAs (Decidable (_ ∧ _))

/-- The four timestamps of one exchange, in nanoseconds. -/
structure Exchange where
  t1 : Int
  t2 : Int
  t3 : Int
  t4 : Int

/-- `measure`'s offset: `((t2 - t1) + (t3 - t4)) / 2`. -/
def offset (x : Exchange) : Int := half ((x.t2 - x.t1) + (x.t3 - x.t4))

/-- `measure`'s round trip: `((t4 - t1) - (t3 - t2)).max(0)`. -/
def roundTrip (x : Exchange) : Int := max 0 ((x.t4 - x.t1) - (x.t3 - x.t2))

/-- `measure`'s bound as written, `E` being the server's root distance. -/
def bound (x : Exchange) (E : Int) : Int := half (roundTrip x) + E

/-- The bound with the round trip's half rounded up. -/
def boundUp (x : Exchange) (E : Int) : Int := (roundTrip x + 1) / 2 + E

/-- The exchange happened as the assumptions say: `θ` is the true offset,
`ε` the server's error, and the packets' true times are in order. -/
structure Honest (x : Exchange) (θ ε E : Int) : Prop where
  server : -E ≤ ε ∧ ε ≤ E
  /-- True times of the four events, in order. -/
  causal : ∃ s1 r2 r3 r4 : Int,
    x.t1 + θ = s1 ∧ x.t2 = r2 + ε ∧ x.t3 = r3 + ε ∧ x.t4 + θ = r4 ∧
    s1 ≤ r2 ∧ r2 ≤ r3 ∧ r3 ≤ r4

/-- The bound as written can miss the true offset by a nanosecond: the
offset and the round trip's half both round, and their errors add. Here the
reply takes 1 ns and everything else is instant. -/
theorem bound_misses :
    ∃ x θ ε E, Honest x θ ε E ∧ ¬ Within (offset x - θ) (bound x E) := by
  refine ⟨⟨5, 10, 10, 6⟩, 5, 0, 0, ⟨by decide, 10, 10, 10, 11, by decide⟩, by decide⟩

/-- With the round trip's half rounded up, the true offset is always within
the bound. -/
theorem boundUp_contains {x : Exchange} {θ ε E : Int} (h : Honest x θ ε E) :
    Within (offset x - θ) (boundUp x E) := by
  obtain ⟨⟨hlo, hhi⟩, s1, r2, r3, r4, h1, h2, h3, h4, a, b, c⟩ := h
  unfold Within boundUp offset roundTrip half
  split <;> omega

end BoundedClock.Ntp
