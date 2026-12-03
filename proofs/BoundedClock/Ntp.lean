/-!
# One NTP exchange (RFC 5905)

The client sends at `t1` and receives at `t4`, by its own wall clock. The
server receives at `t2` and transmits at `t3`, by its clock. All four are
nanoseconds. `measure` in `ntp/packet.rs` turns them into an offset and a
bound: actual time is the client's wall clock plus `offset`, give or take
`bound`.

What the proof assumes, and nothing else:
* actual time is the client's wall clock plus `θ`, the offset being
  measured, for the length of the exchange;
* the server's clock is within the root distance plus `2^precision` s it
  claims of actual time when it reads each timestamp, which `from_ntp` then
  floors to a nanosecond;
* the request arrives no earlier than it's sent, the reply is sent no
  earlier than the request arrives, and arrives no earlier than it's sent.

Actual time needn't be a whole nanosecond, so `Honest` counts it in `1/q`
ns, for any `q`.
-/

namespace BoundedClock.Ntp

/-- Rust's `/ 2` on a signed integer, which rounds toward zero. -/
def half (x : Int) : Int := if 0 ≤ x then x / 2 else -((-x) / 2)

/-- Rust's `div_ceil` on an unsigned integer. -/
def ceilDiv (a b : Nat) : Nat := a / b + if a % b = 0 then 0 else 1

theorem ceilDiv_covers {a b : Nat} (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  have := Nat.div_add_mod a b
  have := Nat.mod_lt a hb
  unfold ceilDiv
  rw [Nat.add_mul, Nat.mul_comm (a / b)]
  split <;> omega

/-- `root_distance`: RFC 5905's `delay / 2 + dispersion`, from 16.16
fixed-point seconds to nanoseconds, rounded up. -/
def rootDistance (delay dispersion : Nat) : Nat :=
  ceilDiv ((delay + 2 * dispersion) * 1000000000) 131072

theorem rootDistance_covers (delay dispersion : Nat) :
    (delay + 2 * dispersion) * 1000000000 ≤ rootDistance delay dispersion * 131072 :=
  ceilDiv_covers (by decide)

/-- `precision_nanos` for the precision `-n`: `2^-n` s in nanoseconds,
rounded up. `measure` refuses `n < 6`, but the bound holds for any `n`. -/
def precision (n : Nat) : Nat := ceilDiv 1000000000 (2 ^ min n 127)

theorem precision_covers (n : Nat) : 1000000000 ≤ precision n * 2 ^ n :=
  Nat.le_trans (ceilDiv_covers (Nat.two_pow_pos _))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.min_le_left n 127)))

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

/-- `measure`'s bound before #18, which truncated the round trip's half. -/
def boundTruncated (x : Exchange) (E : Int) : Int := half (roundTrip x) + E

/-- `measure`'s bound: the round trip's half rounded up, plus `D`, the
server's root distance and precision and the nanosecond `from_ntp` may
floor away. -/
def bound (x : Exchange) (D : Int) : Int := (roundTrip x + 1) / 2 + D

/-- `θ` lies in `range` of the sample `offset ± b`, as `select` reads it. -/
def InRange (x : Exchange) (b θ : Int) : Prop := offset x - b ≤ θ ∧ θ ≤ offset x + b

/-- The offsets the timestamps allow when each server timestamp is within
`D` of actual time: the server received no earlier than the client sent,
and transmitted no later than the client received. -/
def Allows (x : Exchange) (D θ : Int) : Prop :=
  x.t3 - x.t4 - D ≤ θ ∧ θ ≤ x.t2 - x.t1 + D

/-- `measure`'s range contains every offset the timestamps allow. -/
theorem bound_contains {x : Exchange} {D θ : Int} (h : Allows x D θ) :
    InRange x (bound x D) θ := by
  unfold Allows at h
  unfold InRange bound offset roundTrip half
  split <;> omega

/-- The server's claimed error, root distance plus precision, is `C / W` ns:
`(delay + 2 dispersion) / 2^17` s plus `2^-n` s. -/
def claimW (n : Nat) : Nat := 131072 * 2 ^ n

def claimC (delay dispersion n : Nat) : Nat :=
  (delay + 2 * dispersion) * 1000000000 * 2 ^ n + 1000000000 * 131072

theorem claim_covered (delay dispersion n : Nat) :
    claimC delay dispersion n ≤ (rootDistance delay dispersion + precision n) * claimW n := by
  have r := Nat.mul_le_mul_right (2 ^ n) (rootDistance_covers delay dispersion)
  have p := Nat.mul_le_mul_right 131072 (precision_covers n)
  unfold claimC claimW
  rw [Nat.add_mul (rootDistance _ _), ← Nat.mul_assoc, Nat.mul_comm 131072 (2 ^ n),
    ← Nat.mul_assoc]
  omega

/-- The exchange happened as the assumptions say, with actual time counted in
`1/q` ns, so it needn't be a whole nanosecond: `Θ / q` is the actual offset;
the server received at `R2` and transmitted at `R3`, and read its clock as
`S2` and `S3`, each off by at most `C / W` ns; `from_ntp` floored those to
`t2` and `t3`; and the packets' actual times are in order. -/
def Honest (x : Exchange) (q W C Θ : Int) : Prop :=
  ∃ R2 R3 S2 S3 : Int,
    (R2 - S2) * W ≤ q * C ∧ (S2 - R2) * W ≤ q * C ∧
    (R3 - S3) * W ≤ q * C ∧ (S3 - R3) * W ≤ q * C ∧
    q * x.t2 ≤ S2 ∧ S2 < q * x.t2 + q ∧ q * x.t3 ≤ S3 ∧ S3 < q * x.t3 + q ∧
    q * x.t1 + Θ ≤ R2 ∧ R2 ≤ R3 ∧ R3 ≤ q * x.t4 + Θ

/-- An honest exchange's actual offset lies in the interval its timestamps
allow, once `E` covers the server's error and `+ 1` the nanosecond
`from_ntp` floors away. -/
theorem honest_allows {x : Exchange} {q W C Θ E : Int} (h : Honest x q W C Θ)
    (hq : 0 < q) (hW : 0 < W) (covered : C ≤ E * W) :
    q * (x.t3 - x.t4 - (E + 1)) ≤ Θ ∧ Θ ≤ q * (x.t2 - x.t1 + (E + 1)) := by
  obtain ⟨R2, R3, S2, S3, a2, b2, a3, b3, f2, g2, f3, g3, o1, o2, o3⟩ := h
  have qC : q * C ≤ q * E * W := by
    rw [Int.mul_assoc]; exact Int.mul_le_mul_of_nonneg_left covered (Int.le_of_lt hq)
  have e2 := Int.le_of_mul_le_mul_right (Int.le_trans a2 qC) hW
  have e3 := Int.le_of_mul_le_mul_right (Int.le_trans b3 qC) hW
  simp only [Int.mul_add, Int.mul_sub, Int.mul_one]
  omega

/-- `measure`'s range contains every actual offset, whole nanosecond or not,
the timestamps allow. -/
theorem bound_contains_scaled {x : Exchange} {q D Θ : Int} (hq : 0 < q)
    (h : q * (x.t3 - x.t4 - D) ≤ Θ ∧ Θ ≤ q * (x.t2 - x.t1 + D)) :
    q * (offset x - bound x D) ≤ Θ ∧ Θ ≤ q * (offset x + bound x D) := by
  have ordered := Int.le_of_mul_le_mul_left (Int.le_trans h.1 h.2) hq
  have lo := (bound_contains (θ := x.t3 - x.t4 - D) ⟨Int.le_refl _, ordered⟩).1
  have hi := (bound_contains (θ := x.t2 - x.t1 + D) ⟨ordered, Int.le_refl _⟩).2
  exact ⟨Int.le_trans (Int.mul_le_mul_of_nonneg_left lo (Int.le_of_lt hq)) h.1,
    Int.le_trans h.2 (Int.mul_le_mul_of_nonneg_left hi (Int.le_of_lt hq))⟩

/-- `measure`'s range contains the actual offset of an exchange whose server
is off by no more than the root distance and precision it claims. -/
theorem measure_contains {x : Exchange} {q Θ : Int} {delay dispersion n : Nat}
    (hq : 0 < q) (h : Honest x q (claimW n) (claimC delay dispersion n) Θ) :
    let b := bound x (rootDistance delay dispersion + precision n + 1)
    q * (offset x - b) ≤ Θ ∧ Θ ≤ q * (offset x + b) :=
  bound_contains_scaled hq (honest_allows h hq
    (by have := Nat.two_pow_pos n; unfold claimW; omega)
    (by have := claim_covered delay dispersion n; exact_mod_cast this))

/-- Truncating the round trip's half, as `measure` did before #18, can miss
the actual offset by a nanosecond, even with exact timestamps: the offset
and the half both round, and their errors add. Here the reply takes 1 ns
and everything else is instant. -/
theorem truncated_misses :
    ∃ x θ, Allows x 0 θ ∧ ¬ InRange x (boundTruncated x 0) θ :=
  ⟨⟨5, 10, 10, 6⟩, 5, by unfold Allows; decide, by unfold InRange; decide⟩

end BoundedClock.Ntp
