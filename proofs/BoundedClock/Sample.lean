/-!
# The sample between two offsets

`vote` in `ntp/select.rs` turns the interval `select` returns, `[low, high]`
in `i128` nanoseconds, into a `Sample` with `sample_between`: the middle,
clamped to `i64`, and the larger distance from it to either end, converted to
`u64` or `u64::MAX` if it doesn't fit. `range` reads the sample back as
`offset ± bound`.

The inputs are assumed within `i128` range, since Rust's `low + high` is an
`i128` add; every range made from an `i64` offset and a `u64` bound is. Under
that, the sample contains every offset the interval does exactly when neither
distance exceeds `u64::MAX`. That holds whenever one sample's range holds
both ends, as it does for `select`'s interval, but fails for wider intervals.
-/

namespace BoundedClock.Sample

def i64Min : Int := -9223372036854775808
def i64Max : Int := 9223372036854775807
def u64Max : Int := 18446744073709551615

/-- `wall::clamp_i64`. -/
def clampI64 (v : Int) : Int := max i64Min (min i64Max v)

/-- `u64::try_from(x).unwrap_or(u64::MAX)`, which also saturates a negative `x`. -/
def toU64 (x : Int) : Int := if 0 ≤ x ∧ x ≤ u64Max then x else u64Max

structure Sample where
  offset : Int
  bound : Int
  deriving DecidableEq

/-- `(low + high).div_euclid(2)`, clamped. Int `/` is `Int.ediv`, which
rounds down for a positive divisor, as `div_euclid` does; `Int.tdiv` would
round toward zero. -/
def middle (low high : Int) : Int := clampI64 ((low + high) / 2)

def sampleBetween (low high : Int) : Sample :=
  ⟨middle low high, toU64 (max (high - middle low high) (middle low high - low))⟩

def Sample.Valid (s : Sample) : Prop :=
  i64Min ≤ s.offset ∧ s.offset ≤ i64Max ∧ 0 ≤ s.bound ∧ s.bound ≤ u64Max

/-- `θ` lies in `range` of the sample. -/
def InRange (s : Sample) (θ : Int) : Prop := s.offset - s.bound ≤ θ ∧ θ ≤ s.offset + s.bound

example : sampleBetween 80 160 = ⟨120, 40⟩ := by decide
example : sampleBetween 5 5 = ⟨5, 0⟩ := by decide
example : sampleBetween (-3) 0 = ⟨-2, 2⟩ := by decide

theorem sampleBetween_contains_iff {low high : Int} (h : low ≤ high) :
    (∀ θ, low ≤ θ → θ ≤ high → InRange (sampleBetween low high) θ) ↔
      high - middle low high ≤ u64Max ∧ middle low high - low ≤ u64Max := by
  simp only [InRange, sampleBetween, toU64]
  constructor
  · intro all
    have lo := all low (Int.le_refl _) h
    have hi := all high h (Int.le_refl _)
    split at lo <;> omega
  · rintro ⟨a, b⟩ θ l r
    split <;> omega

/-- The range of one answer's sample holds both ends. `select`'s ends are
each covered by a majority of the answers' ranges, and two majorities share a
range. -/
def OneRangeHolds (low high : Int) : Prop :=
  ∃ s : Sample, s.Valid ∧ InRange s low ∧ InRange s high

theorem sampleBetween_contains {low high θ : Int} (h : OneRangeHolds low high)
    (l : low ≤ θ) (r : θ ≤ high) : InRange (sampleBetween low high) θ := by
  obtain ⟨⟨o, b⟩, ⟨_, _, _, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ := h
  refine (sampleBetween_contains_iff (Int.le_trans l r)).2 ?_ θ l r
  unfold middle clampI64 i64Min i64Max u64Max at *
  omega

/-- An interval wider than twice `u64::MAX` saturates the bound and loses an
end, even with no clamping. -/
theorem wide_misses {low high : Int} (w : 2 * u64Max < high - low) :
    ¬ InRange (sampleBetween low high) low ∨ ¬ InRange (sampleBetween low high) high := by
  simp only [InRange, sampleBetween, toU64]
  split <;> unfold middle clampI64 i64Min i64Max u64Max at * <;> omega

/-- A point past the `i64` range by more than `u64::MAX` loses itself to the
clamp, even with no width. -/
theorem clamped_misses {x : Int} (h : i64Max + u64Max < x ∨ x < i64Min - u64Max) :
    ¬ InRange (sampleBetween x x) x := by
  simp only [InRange, sampleBetween, toU64]
  split <;> unfold middle clampI64 i64Min i64Max u64Max at * <;> omega

end BoundedClock.Sample
