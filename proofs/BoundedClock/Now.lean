import BoundedClock.Measured
import BoundedClock.Ntp
import BoundedClock.Span

/-!
# A reading

`Sampled::now` in `wall.rs` reads every sample in the window at one moment,
meets the ranges that don't fault, and turns where they meet into a reading
with `spanning`: a fault when its half-width passes `MAX_BOUND`, and
otherwise each end clamped into `u64`, `0` below (E9) and `u64::MAX` above
(E8). Actual time is a `Nanos` (A9), so neither clamp moves an end past it.
-/

namespace BoundedClock.Now

open Sample Drift Taken Measured Meet

/-- `u64::try_from(at.max(0)).unwrap_or(u64::MAX)`. -/
def clamp (x : Int) : Nat := (toU64 (max 0 x)).toNat

/-- `wall::spanning`. `Ntp.half` is Rust's `/ 2`, which rounds toward zero. -/
def spanning (lo hi : Int) : Option Span :=
  if maxBound < Ntp.half (hi - lo) then none else some ⟨clamp lo, clamp hi⟩

example : spanning (-5) 10 = some ⟨0, 10⟩ := by decide
example : spanning (u64Max - 3) (u64Max + 7) =
    some ⟨18446744073709551612, 18446744073709551615⟩ := by decide
example : spanning 0 2000000001 = some ⟨0, 2000000001⟩ := by decide
example : spanning 0 2000000002 = none := by decide

/-- G15: `spanning` gives no reading wider than the cap. Clamping only
narrows one. -/
theorem spanning_capped {lo hi : Int} {r : Span} (h : spanning lo hi = some r) : r.Capped := by
  unfold spanning at h
  split at h
  · cases h
  · rename_i narrow
    cases h
    unfold maxBound Ntp.half at narrow
    unfold Span.Capped maxBound clamp toU64 u64Max
    dsimp only
    split at narrow <;> split <;> split <;> omega

/-- E10: a reading is refused exactly when where the ranges meet, before any
clamp, is wider than the cap. -/
theorem spanning_none_iff {lo hi : Int} :
    spanning lo hi = none ↔ maxBound < Ntp.half (hi - lo) := by
  unfold spanning
  split <;> simp [*]

/-- E8, E9: where the ranges meet holds actual time, and so does the reading
`spanning` clamps from it. -/
theorem spanning_brackets {lo hi τ : Int} {r : Span} (held : lo ≤ τ ∧ τ ≤ hi)
    (nanos : 0 ≤ τ ∧ τ ≤ u64Max) (h : spanning lo hi = some r) : r.Brackets τ.toNat := by
  unfold spanning at h
  split at h
  · cases h
  · cases h
    unfold Span.Brackets clamp toU64
    unfold u64Max at *
    dsimp only
    constructor <;> split <;> omega

theorem spanning_wellFormed {lo hi : Int} {r : Span} (le : lo ≤ hi)
    (h : spanning lo hi = some r) : r.earliest ≤ r.latest := by
  unfold spanning at h
  split at h
  · cases h
  · cases h
    unfold clamp toU64
    dsimp only
    split <;> split <;> omega

def window (older : List Taken) (newest : Taken) : List Taken := older ++ [newest]

/-- `Sampled::now`, over the window `older ++ [newest]` and its drift, `of`
it: a fault when the measured range breaks the drift limit. `past` is `Leaps::may_be_past`, which only turns a reading into a
fault. -/
def now (older : List Taken) (newest : Taken) (m : Moment) (past : Nat → Bool) : Option Span :=
  let g := of (window older newest)
  (range newest m g).bind fun _ =>
    if breaksLimit (window older newest) then none
    else (meet ((window older newest).filterMap (range · m g))).bind fun p =>
      (spanning p.1 p.2).bind fun r => if past r.latest then none else some r

example : now [⟨⟨100, 50⟩, ⟨1000, 500, 0, 500, 0, 0⟩⟩] ⟨⟨100, 7⟩, ⟨1000, 500, 2, 500, 0, 0⟩⟩
    ⟨11000, 10500, 3, 10500, 0, 0⟩ (fun _ => false) = some ⟨11082, 11118⟩ := by decide

theorem now_spans {older : List Taken} {newest : Taken} {m : Moment} {past : Nat → Bool}
    {r : Span} (h : now older newest m past = some r) :
    ∃ p, meet ((window older newest).filterMap (range · m (of (window older newest)))) = some p ∧
      spanning p.1 p.2 = some r := by
  simp only [now, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · cases h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨p, hp, r', hr, hpast⟩ := h
  split at hpast
  · cases hpast
  · cases hpast
    exact ⟨p, hp, hr⟩

/-- A window past the drift limit gives no reading. -/
theorem now_faults_past_limit {older : List Taken} {newest : Taken} {m : Moment}
    {past : Nat → Bool} (h : breaksLimit (window older newest) = true) :
    now older newest m past = none := by
  simp [now, h]

/-- G1 for `Sampled::now`. -/
theorem now_wellFormed {older : List Taken} {newest : Taken} {m : Moment} {past : Nat → Bool}
    {r : Span} (h : now older newest m past = some r) : r.earliest ≤ r.latest := by
  obtain ⟨p, hp, hr⟩ := now_spans h
  exact spanning_wellFormed (meet_le hp) hr

/-- G15 for `Sampled::now`. -/
theorem now_capped {older : List Taken} {newest : Taken} {m : Moment} {past : Nat → Bool}
    {r : Span} (h : now older newest m past = some r) : r.Capped := by
  obtain ⟨_, _, hr⟩ := now_spans h
  exact spanning_capped hr

/-- When every range of the window that doesn't fault holds actual time,
the reading does. -/
theorem now_brackets {older : List Taken} {newest : Taken} {m : Moment} {past : Nat → Bool}
    {r : Span} {τ : Int}
    (each : ∀ t ∈ window older newest, ∀ p, range t m (of (window older newest)) = some p →
      Holds τ p)
    (nanos : 0 ≤ τ ∧ τ ≤ u64Max) (h : now older newest m past = some r) :
    r.Brackets τ.toNat := by
  obtain ⟨p, hp, hr⟩ := now_spans h
  refine spanning_brackets (meet_ends (L := (· ≤ τ)) (H := (τ ≤ ·)) (fun q hq => ?_) hp) nanos hr
  obtain ⟨t, ht, hq⟩ := List.mem_filterMap.mp hq
  exact each t ht q hq

/-- What a sample of the window, read at `m`, rests on: A6 from its moment
to `m`, with `τ₀` and `τ₁` actual time at each; the unslewed count within
A5 and, over the baseline, A11's floor; and its moment a valid one. A6's
limitation and the count are asked only with no change in the time suspended:
across one, `range` faults. -/
structure Read (g : Drifting) (num den : Int) (t : Taken) (m : Moment) (τ₀ τ₁ : Int) where
  a6 : A6 t.moment m τ₀ τ₁
  seen : ¬t.moment.suspendedBefore m → a6.Seen (grown g (elapsed t.moment m))
  counted : ¬t.moment.suspendedBefore m → Counted num den g (elapsed t.moment m) a6.counted
  nanos : 0 ≤ τ₀
  valid : t.moment.Valid

/-- G2's step from the window to a reading: when the rate is steady across
the window (A11), and each sample held actual time at its moment and rests
on A5, A6 and A11 since, the reading holds actual time at `m`. -/
theorem now_brackets_measured {older : List Taken} {newest : Taken} {m : Moment}
    {past : Nat → Bool} {r : Span} {q num den τ₁ : Int} {τ : Taken → Int}
    (hq : 0 < q) (hd : 0 < den) (held : ∀ s ∈ window older newest, Held q s (τ s))
    (steady : Steady q τ num den (window older newest))
    (reads : ∀ t ∈ window older newest, ∃ τ₀,
      Nonempty (Read (of (window older newest)) num den t m τ₀ τ₁) ∧
        InRange t.sample (τ₀ - t.moment.wall))
    (nanos : 0 ≤ τ₁ ∧ τ₁ ≤ u64Max) (valid : m.Valid) (h : now older newest m past = some r) :
    r.Brackets τ₁.toNat := by
  refine now_brackets (fun t ht p hp => ?_) nanos h
  obtain ⟨τ₀, ⟨rd⟩, inRange⟩ := reads t ht
  exact range_contains_measured rd.a6 rd.seen hq hd held steady rd.counted ⟨rd.nanos, nanos.2⟩
    ⟨rd.valid, valid⟩ inRange hp

end BoundedClock.Now
