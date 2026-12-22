import BoundedClock.Drift

/-!
# Aging an answer

`Answer::aged` in `ntp/packet.rs` moves an answer's sample from the moment
its request was sent to a later moment `stamped`: the offset follows the
monotonic clock's elapsed time against the wall clock's, and the bound grows
by `drift` of the monotonic elapsed time.

A moment is one point on the line it draws, its wall clock at its monotonic
midpoint; `docs/specs/clock.md` says why neither moment's uncertainty enters.
-/

namespace BoundedClock.Aged

open Sample Drift

/-- `Moment`'s `wall` and `monotonic`. -/
structure Moment where
  wall : Int
  monotonic : Int

def Moment.Valid (x : Moment) : Prop :=
  0 ≤ x.wall ∧ x.wall ≤ u64Max ∧ 0 ≤ x.monotonic ∧ x.monotonic ≤ u64Max

/-- `stamped.monotonic.saturating_sub(taken.monotonic)`. -/
def elapsed (taken stamped : Moment) : Int := max 0 (stamped.monotonic - taken.monotonic)

def agedBy (grow : Int → Int) (s : Sample) (taken stamped : Moment) : Sample :=
  ⟨clampI64 (s.offset + elapsed taken stamped - (stamped.wall - taken.wall)),
    min u64Max (s.bound + grow (elapsed taken stamped))⟩

def aged : Sample → Moment → Moment → Sample := agedBy drift

example : aged ⟨-3, 7⟩ ⟨50000000000, 1000000000⟩ ⟨52000000000, 3000000000⟩ = ⟨-3, 1000509⟩ := by
  decide

theorem aged_valid {s : Sample} (h : s.Valid) (taken stamped : Moment) :
    (aged s taken stamped).Valid := by
  simp only [Sample.Valid, aged, agedBy, drift, driftAt, maxDriftPpb, ρ, elapsed, clampI64,
    i64Min, i64Max, u64Max] at *
  omega

/-- The bound never shrinks, and grows by no more than `drift`; it saturates
at `u64::MAX` rather than wrapping. -/
theorem aged_grows {s : Sample} (h : s.Valid) (taken stamped : Moment) :
    s.bound ≤ (aged s taken stamped).bound ∧
      (aged s taken stamped).bound ≤ s.bound + drift (elapsed taken stamped) := by
  simp only [Sample.Valid, aged, agedBy, drift, driftAt, maxDriftPpb, ρ, elapsed, u64Max] at *
  omega

/-- G2's step through `aged`: if the sample's range held the actual offset
when the request was sent, and A5 held since, the aged range holds the
actual offset at `stamped`. The actual offset must fit an `i64`; a saturated
bound then covers every `i64`. -/
theorem aged_contains {s : Sample} {taken stamped : Moment} {τ₀ τ₁ : Int} (h : s.Valid)
    (ht : taken.Valid) (hs : stamped.Valid) (later : taken.monotonic ≤ stamped.monotonic)
    (a5 : A5 (stamped.monotonic - taken.monotonic) (τ₁ - τ₀))
    (fits : i64Min ≤ τ₁ - stamped.wall ∧ τ₁ - stamped.wall ≤ i64Max)
    (held : InRange s (τ₀ - taken.wall)) :
    InRange (aged s taken stamped) (τ₁ - stamped.wall) := by
  have := a5_within (Int.sub_nonneg_of_le later)
    (by unfold Moment.Valid at ht hs; omega) a5
  simp only [Sample.Valid, InRange, aged, agedBy, elapsed, clampI64, i64Min, i64Max,
    u64Max] at *
  rw [Int.max_eq_right (Int.sub_nonneg_of_le later)]
  omega

/-- Growing by 500 ppm of monotonic time, as before #48, misses actual time
by a nanosecond: over 3,998,000 ns of monotonic time, 4,000,000 ns of actual
time pass, within A5, but the bound grows by 1,999. -/
theorem monotonic_rate_misses :
    ∃ s taken stamped τ₀ τ₁, s.Valid ∧ InRange s (τ₀ - taken.wall) ∧
      A5 (stamped.monotonic - taken.monotonic) (τ₁ - τ₀) ∧
      ¬ InRange (agedBy (· * 500 / 1000000) s taken stamped) (τ₁ - stamped.wall) :=
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨3998000, 3998000⟩, 0, 4000000, by
    simp only [Sample.Valid, InRange, A5, ρ, agedBy, elapsed, clampI64, i64Min, i64Max, u64Max]
    decide⟩

end BoundedClock.Aged
