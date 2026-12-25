import BoundedClock.Taken
import BoundedClock.Meet

/-!
# The measured allowance

`Drift::of` in `wall.rs` measures the unslewed clock's rate from the window.
Each sample gives actual time less the unslewed clock, and each pair of
samples bounds how fast that moved between them, per unit of unslewed time,
in ppb, rounded outward. The rate lies where every pair's range meets. The
allowance is the larger end in size, plus half, plus `FLOOR_PPB`, capped at
`MAX_DRIFT_PPB`; `Drift::grown` applies it over the window's baseline and
the drift limit past it.

A rate may be a fraction of a ppb, so a rate `num / den`, with `den > 0`,
lies in `[low, high]` when `low * den ≤ num ≤ high * den`.
-/

namespace BoundedClock.Measured

open Sample Drift Taken Meet

def floorPpb : Int := 20000

/-- `MARGIN_PERCENT`. -/
def margin : Int := 50

/-- The rate `num / den` lies in `[low, high]`. -/
def InRate (low high num den : Int) : Prop := low * den ≤ num ∧ num ≤ high * den

/-- `wall + offset - unslewed`. -/
def offset (t : Taken) : Int := t.moment.wall + t.sample.offset - t.moment.unslewed

def span (earlier later : Taken) : Int := later.moment.unslewed - earlier.moment.unslewed

/-- One pair's range, as `measure` pushes it, or `none` when `later` isn't
later in unslewed time. `/` rounds down for a positive divisor, as
`div_euclid` does. -/
def pairRange (earlier later : Taken) : Option (Int × Int) :=
  if span earlier later ≤ 0 then none
  else
    let moved := offset later - offset earlier
    let slop := earlier.sample.bound + later.sample.bound + earlier.moment.uncertainty +
      later.moment.uncertainty
    some (1000000000 * (moved - slop) / span earlier later,
      -(1000000000 * -(moved + slop) / span earlier later))

/-- `measure`'s loops: each sample, paired with every one before it. -/
def pairsAfter (earlier : List Taken) : List Taken → List (Int × Int)
  | [] => []
  | later :: rest => earlier.filterMap (pairRange · later) ++ pairsAfter (earlier ++ [later]) rest

/-- `wall::measure`. -/
def measure (samples : List Taken) : Option (Int × Int) := meet (pairsAfter [] samples)

/-- The allowance `Drift::of` takes from a measured range. -/
def allowanceOf (m : Int × Int) : Int :=
  let worst := min u64Max (max (max m.1 (-m.1)) (max m.2 (-m.2)))
  min maxDriftPpb (min u64Max (min u64Max (worst * (100 + margin)) / 100 + floorPpb))

def unslewedOr0 (t : Option Taken) : Int := t.elim 0 (·.moment.unslewed)

/-- `Drift::of`'s allowance and baseline. -/
def of (samples : List Taken) : Drifting :=
  match measure samples with
  | none => unmeasured
  | some m =>
    ⟨allowanceOf m, max 0 (unslewedOr0 samples.getLast? - unslewedOr0 samples.head?)⟩

theorem allowanceOf_within (m : Int × Int) : floorPpb ≤ allowanceOf m ∧ allowanceOf m ≤ maxDriftPpb := by
  simp only [allowanceOf, maxDriftPpb_eq, floorPpb, margin, u64Max]
  omega

/-- The measured allowance is at least the floor and never exceeds
`MAX_DRIFT_PPB`, and the baseline is never negative. -/
theorem of_within (samples : List Taken) :
    floorPpb ≤ (of samples).allowance ∧ (of samples).allowance ≤ maxDriftPpb ∧ 0 ≤ (of samples).baseline := by
  unfold of
  split
  · simp only [unmeasured, maxDriftPpb_eq, floorPpb]; omega
  · have := allowanceOf_within ‹_›
    dsimp only
    omega

/-- What a sample says of actual time `τ` at its moment, in units of
`1/q` ns: within its bound and its moment's uncertainty of its middle.
Actual time is a point on a line that needn't pass through whole
nanoseconds, so a steady rate needs the finer scale. `InRange` at the
unslewed instant implies it, as `held_of_inRange` shows. -/
def Held (q : Int) (t : Taken) (τ : Int) : Prop :=
  τ - q * (t.moment.wall + t.sample.offset) ≤ q * (t.sample.bound + t.moment.uncertainty) ∧
    q * (t.moment.wall + t.sample.offset) - τ ≤ q * (t.sample.bound + t.moment.uncertainty)

theorem held_of_inRange {t : Taken} {τ : Int} (hu : 0 ≤ t.moment.uncertainty)
    (h : InRange t.sample (τ - t.moment.wall)) : Held 1 t τ := by
  unfold Held InRange at *
  omega

/-- How far actual time moved past the unslewed clock from `earlier` to
`later`, in units of `1/q` ns. Their actual rate is
`1e9 · deviation / (q · span)` ppb. -/
def deviation (q : Int) (τ : Taken → Int) (earlier later : Taken) : Int :=
  τ later - q * later.moment.unslewed - (τ earlier - q * earlier.moment.unslewed)

/-- Each pair's range holds the actual rate between its samples. -/
theorem pair_contains {q : Int} {τ : Taken → Int} {earlier later : Taken} {low high : Int}
    (hq : 0 < q) (held₀ : Held q earlier (τ earlier)) (held₁ : Held q later (τ later))
    (h : pairRange earlier later = some (low, high)) :
    0 < span earlier later ∧
      InRate low high (1000000000 * deviation q τ earlier later) (q * span earlier later) := by
  unfold pairRange at h
  split at h
  · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hs : 0 < span earlier later := by omega
    generalize hm : offset later - offset earlier = moved
    generalize hl : earlier.sample.bound + later.sample.bound + earlier.moment.uncertainty +
      later.moment.uncertainty = slop
    have near : q * (moved - slop) ≤ deviation q τ earlier later ∧
        deviation q τ earlier later ≤ q * (moved + slop) := by
      unfold Held at held₀ held₁
      simp only [deviation, offset, ← hm, ← hl] at *
      constructor <;> grind
    have lo := Int.mul_le_mul_of_nonneg_left
      (Int.ediv_mul_le (1000000000 * (moved - slop)) (Int.ne_of_gt hs)) (Int.le_of_lt hq)
    have hi := Int.mul_le_mul_of_nonneg_left
      (Int.ediv_mul_le (1000000000 * -(moved + slop)) (Int.ne_of_gt hs)) (Int.le_of_lt hq)
    refine ⟨hs, ?_, ?_⟩ <;> grind

theorem mem_pairsAfter {p : Int × Int} :
    ∀ {earlier rest : List Taken}, p ∈ pairsAfter earlier rest →
      ∃ a b, (a ∈ earlier ∨ a ∈ rest) ∧ b ∈ rest ∧ pairRange a b = some p
  | _, [], h => by cases h
  | earlier, later :: rest, h => by
    simp only [pairsAfter, List.mem_append, List.mem_filterMap] at h
    rcases h with ⟨a, ha, hp⟩ | h
    · exact ⟨a, later, .inl ha, List.mem_cons_self, hp⟩
    · obtain ⟨a, b, ha, hb, hp⟩ := mem_pairsAfter h
      refine ⟨a, b, ?_, List.mem_cons_of_mem _ hb, hp⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with (ha | rfl) | ha
      · exact .inl ha
      · exact .inr List.mem_cons_self
      · exact .inr (List.mem_cons_of_mem _ ha)

/-- Over the window, actual time runs at a steady rate `num / den` against
the unslewed clock: every pair of samples moved by it. This is A11's
steady rate across the window; a sudden change shows as a `Drifted`
sample, which restarts the window. -/
def Steady (q : Int) (τ : Taken → Int) (num den : Int) (samples : List Taken) : Prop :=
  ∀ a ∈ samples, ∀ b ∈ samples, 1000000000 * deviation q τ a b * den = num * (q * span a b)

/-- G2's step through `measure`: when every sample held actual time and the
rate was steady across the window, the measured range holds the rate. -/
theorem measure_contains {q : Int} {τ : Taken → Int} {samples : List Taken} {num den : Int}
    {m : Int × Int} (hq : 0 < q) (hd : 0 < den) (held : ∀ t ∈ samples, Held q t (τ t))
    (steady : Steady q τ num den samples) (h : measure samples = some m) :
    InRate m.1 m.2 num den := by
  refine meet_ends (L := (· * den ≤ num)) (H := (num ≤ · * den)) (fun p hp => ?_) h
  obtain ⟨a, b, ha, hb, hp⟩ := mem_pairsAfter hp
  simp only [List.not_mem_nil, false_or] at ha
  obtain ⟨hs, lo, hi⟩ := pair_contains hq (held a ha) (held b hb) hp
  have hqs := Int.mul_pos hq hs
  have eq := steady a ha b hb
  have := Int.mul_le_mul_of_nonneg_right lo (Int.le_of_lt hd)
  have := Int.mul_le_mul_of_nonneg_right hi (Int.le_of_lt hd)
  constructor
  · apply Int.le_of_mul_le_mul_right (a := q * span a b) _ hqs; grind
  · apply Int.le_of_mul_le_mul_right (a := q * span a b) _ hqs; grind

/-- Over unslewed time `e`, the unslewed clock counted actual time `d` at
a rate within the floor of `num / den`: A11 during a read. -/
def Wander (num den e d : Int) : Prop :=
  1000000000 * (d - e) * den - num * e ≤ floorPpb * e * den ∧
    num * e - 1000000000 * (d - e) * den ≤ floorPpb * e * den

/-- A rate within the floor of the measured range, and within A5, stays
within the allowance. -/
theorem allowance_covers {lo hi num den e d : Int} (hd : 0 < den) (he : 0 ≤ e ∧ e ≤ u64Max)
    (rate : InRate lo hi num den) (a5 : A5 e d) (wander : Wander num den e d) :
    d - e ≤ driftAt (allowanceOf (lo, hi)) e ∧ e - d ≤ driftAt (allowanceOf (lo, hi)) e := by
  have w := a5_within he.1 he.2 a5
  generalize ha : allowanceOf (lo, hi) = a
  by_cases cap : a = maxDriftPpb
  · subst cap; exact w
  have ends : hi + floorPpb ≤ a ∧ floorPpb - lo ≤ a := by
    have := allowanceOf_within (lo, hi)
    simp only [allowanceOf, maxDriftPpb_eq, floorPpb, margin, u64Max] at *
    omega
  have ed := Int.mul_nonneg he.1 (Int.le_of_lt hd)
  have := Int.mul_le_mul_of_nonneg_right rate.1 he.1
  have := Int.mul_le_mul_of_nonneg_right rate.2 he.1
  have := Int.mul_le_mul_of_nonneg_right ends.1 ed
  have := Int.mul_le_mul_of_nonneg_right ends.2 ed
  unfold Wander at wander
  have up : 1000000000 * (d - e) ≤ e * a :=
    Int.le_of_mul_le_mul_right (a := den) (by grind) hd
  have down : 1000000000 * (e - d) ≤ e * a :=
    Int.le_of_mul_le_mul_right (a := den) (by grind) hd
  simp only [drift, driftAt] at *
  omega

/-- The unslewed count over a read: `e` of unslewed time, the first
`min e baseline` of it at a rate within the floor of the window's, the rest
within A5 only. The actual time it counted splits the same way. -/
structure Counted (num den : Int) (g : Drifting) (e counted : Int) where
  within : Int
  beyond : Int
  split : counted = within + beyond
  a5_within : A5 (min e g.baseline) within
  a5_beyond : A5 (e - min e g.baseline) beyond
  wander : Wander num den (min e g.baseline) within

/-- The link to `range_contains`: under a steady rate across the window, a
count that wanders within the floor of it over the baseline and keeps A5
past it is within `grown` of the actual time it counted. -/
theorem measured_covers {q : Int} {τ : Taken → Int} {samples : List Taken} {num den e counted : Int}
    (hq : 0 < q) (hd : 0 < den) (he : 0 ≤ e ∧ e ≤ u64Max) (held : ∀ t ∈ samples, Held q t (τ t))
    (steady : Steady q τ num den samples) (c : Counted num den (of samples) e counted) :
    counted - e ≤ grown (of samples) e ∧ e - counted ≤ grown (of samples) e := by
  have ⟨_, _, hb⟩ := of_within samples
  have hb' : e - min e (of samples).baseline = max 0 (e - (of samples).baseline) := by omega
  have beyond := a5_within (by omega) (by omega) c.a5_beyond
  have whole : A5 e counted := by
    have := c.a5_within; have := c.a5_beyond; have := c.split
    simp only [A5, ρ] at *; omega
  have whole := a5_within he.1 he.2 whole
  have first : c.within - min e (of samples).baseline ≤
      driftAt (of samples).allowance (min e (of samples).baseline) ∧
      min e (of samples).baseline - c.within ≤
        driftAt (of samples).allowance (min e (of samples).baseline) := by
    cases hm : measure samples with
    | none =>
      have hb0 : (of samples).baseline = 0 := by simp only [of, hm, unmeasured]
      have := c.a5_within
      simp only [hb0, Int.min_eq_right he.1, A5, ρ, driftAt, Int.zero_mul] at this ⊢
      omega
    | some m =>
      have hof : (of samples).allowance = allowanceOf m := by simp only [of, hm]
      rw [hof]
      exact allowance_covers hd (by omega) (measure_contains hq hd held steady hm) c.a5_within
        c.wander
  have := c.split
  rw [hb'] at beyond
  simp only [grown, drift, driftAt, u64Max] at *
  omega

/-- G2's step from the window to a reading: `range_contains`, with the
unslewed count justified by the measured allowance rather than assumed. -/
theorem range_contains_measured {q : Int} {τ : Taken → Int} {samples : List Taken} {num den : Int}
    {t : Taken} {now : Moment} {τ₀ τ₁ lo hi : Int} (h : A6 t.moment now τ₀ τ₁)
    (seen : ¬t.moment.suspendedBefore now → h.Seen (grown (of samples) (elapsed t.moment now)))
    (hq : 0 < q) (hd : 0 < den) (held : ∀ s ∈ samples, Held q s (τ s))
    (steady : Steady q τ num den samples)
    (c : ¬t.moment.suspendedBefore now →
      Counted num den (of samples) (elapsed t.moment now) h.counted)
    (nanos : 0 ≤ τ₀ ∧ τ₁ ≤ u64Max) (valid : t.moment.Valid ∧ now.Valid)
    (inRange : InRange t.sample (τ₀ - t.moment.wall))
    (read : range t now (of samples) = some (lo, hi)) : lo ≤ τ₁ ∧ τ₁ ≤ hi := by
  have he : 0 ≤ elapsed t.moment now ∧ elapsed t.moment now ≤ u64Max := by
    simp only [elapsed, Aged.elapsed, Moment.Valid, Aged.Moment.Valid] at *; omega
  exact range_contains h seen (fun still => measured_covers hq hd he held steady (c still)) nanos
    valid inRange read

/-- `FASTEST_PPB`. -/
def fastestPpb : Int := ρ * 1000000000 / (1000000 - ρ)

/-- `SLOWEST_PPB`. -/
def slowestPpb : Int := -(ρ * 1000000000 / (1000000 + ρ))

example : fastestPpb = 500250 ∧ slowestPpb = -499750 := by decide

/-- `Drift::breaks_limit`: the whole measured range is past the limit. -/
def breaksLimit (samples : List Taken) : Bool :=
  match measure samples with
  | none => false
  | some m => decide (fastestPpb < m.1 ∨ m.2 < slowestPpb)

/-- The fault never fires on a clock within A5: when every sample held actual
time and, between any two, the unslewed clock counted within A5 of it, the
measured range isn't past the limit. No steady rate is assumed. -/
theorem a5_never_breaks_limit {q : Int} {τ : Taken → Int} {samples : List Taken}
    (hq : 0 < q) (held : ∀ t ∈ samples, Held q t (τ t))
    (a5 : ∀ a ∈ samples, ∀ b ∈ samples, 0 < span a b → A5 (q * span a b) (τ b - τ a)) :
    breaksLimit samples = false := by
  unfold breaksLimit
  split
  · rfl
  rename_i m h
  have ends : m.1 ≤ fastestPpb ∧ slowestPpb ≤ m.2 := by
    refine meet_ends (L := (· ≤ fastestPpb)) (H := (slowestPpb ≤ ·)) (fun p hp => ?_) h
    obtain ⟨a, b, ha, hb, hp⟩ := mem_pairsAfter hp
    simp only [List.not_mem_nil, false_or] at ha
    obtain ⟨hs, lo, hi⟩ := pair_contains hq (held a ha) (held b hb) hp
    have hqs := Int.mul_pos hq hs
    have within := a5 a ha b hb hs
    have moved : τ b - τ a = deviation q τ a b + q * span a b := by
      unfold deviation span; grind
    rw [moved] at within
    simp only [A5, ρ] at within
    have fast : fastestPpb = 500250 := by decide
    have slow : slowestPpb = -499750 := by decide
    rw [fast, slow]
    constructor
    · have : p.1 < 500251 := by
        apply Int.lt_of_mul_lt_mul_right (a := q * span a b) _ (Int.le_of_lt hqs)
        omega
      omega
    · have : -499751 < p.2 := by
        apply Int.lt_of_mul_lt_mul_right (a := q * span a b) _ (Int.le_of_lt hqs)
        omega
      omega
  simp only [decide_eq_false_iff_not]
  omega

/-- A clock 800 ppm fast or slow of its rate, with two exact samples 64 s
apart, is past the limit. E43. -/
theorem past_limit_breaks :
    breaksLimit [⟨⟨0, 0⟩, at' 0 0 0⟩, ⟨⟨51200000, 0⟩, at' 64000000000 64000000000 0⟩] = true ∧
      breaksLimit [⟨⟨0, 0⟩, at' 0 0 0⟩, ⟨⟨-51200000, 0⟩, at' 64000000000 64000000000 0⟩] = true := by
  decide

/-- Two exact samples 1,000 s apart measure a rate of 0, so the allowance is
the floor. Over the next second the unslewed clock counts 30 ppm slow,
within A5 but past the floor, and `grown` falls short of it: the floor is
an assumption on how far the rate wanders, A11, not something the clock
checks before a resync. E40. -/
theorem wander_past_floor_misses :
    ∃ samples, measure samples = some (0, 0) ∧ (of samples).allowance = floorPpb ∧
      A5 1000000000 1000030000 ∧
      ¬ (1000030000 - 1000000000 ≤ grown (of samples) 1000000000) :=
  ⟨[⟨⟨0, 0⟩, at' 0 0 0⟩, ⟨⟨0, 0⟩, at' 1000000000000 1000000000000 0⟩], by decide, by decide,
    by simp only [A5, ρ]; decide, by decide⟩

end BoundedClock.Measured
