import BoundedClock.Taken

/-!
# Aging an answer

`Answer::aged` in `ntp/packet.rs` moves an answer's sample from the moment
its request was sent to a later moment `stamped`: the offset follows the
unslewed clock's elapsed time against the wall clock's, and the bound grows
by `drift` of the unslewed elapsed time and by `Taken.widening` of the two
moments, which faults as it does between a sample and a reading.

The stored moment's uncertainty, and the sent moment's, enter only through the
widening; `docs/specs/clock.md` says why the line each draws needs neither.
-/

namespace BoundedClock.Aged

open Sample Drift Taken

def agedBy (grow : Int → Int) (s : Sample) (taken stamped : Moment) : Option Sample :=
  (widening taken stamped).map fun widen =>
    ⟨clampI64 (s.offset + elapsed taken stamped - (stamped.wall - taken.wall)),
      min u64Max (s.bound + grow (elapsed taken stamped) + widen)⟩

def aged : Sample → Moment → Moment → Option Sample := agedBy drift

example : aged ⟨-3, 7⟩ (at' 50000000000 1000000000 2) (at' 52000000000 3000000000 3) =
    some ⟨-3, 1000514⟩ := by decide

example : aged ⟨0, 7⟩ (at' 0 0 0) (at' 50000000 0 0) = none := by decide

private theorem aged_of_some {s r : Sample} {taken stamped : Moment} (ht : taken.Valid)
    (hs : stamped.Valid) (read : aged s taken stamped = some r) :
    ∃ w, widening taken stamped = some w ∧ ¬taken.suspendedBefore stamped ∧
      w = min u64Max (max (stamped.wall - taken.wall - slewedElapsed taken stamped)
          (-(stamped.wall - taken.wall - slewedElapsed taken stamped)) +
        (taken.uncertainty + stamped.uncertainty)) ∧
      r = ⟨clampI64 (s.offset + elapsed taken stamped - (stamped.wall - taken.wall)),
        min u64Max (s.bound + drift (elapsed taken stamped) + w)⟩ := by
  unfold aged agedBy at read
  generalize hw : widening taken stamped = widen at read
  cases widen with
  | none => cases read
  | some w =>
    have hu : 0 ≤ taken.uncertainty + stamped.uncertainty := by
      unfold Moment.Valid at ht hs; omega
    simp only [Option.map, Option.some.injEq] at read
    exact ⟨w, rfl, (widening_some hu hw).1, (widening_some hu hw).2, read.symm⟩

theorem aged_valid {s r : Sample} {taken stamped : Moment} (h : s.Valid) (ht : taken.Valid)
    (hs : stamped.Valid) (read : aged s taken stamped = some r) : r.Valid := by
  obtain ⟨w, _, _, hw, rfl⟩ := aged_of_some ht hs read
  unfold Moment.Valid at ht hs
  simp only [Sample.Valid, drift, driftAt, maxDriftPpb, ρ, elapsed, clampI64,
    i64Min, i64Max, u64Max] at *
  omega

/-- The bound never shrinks, and grows by no more than `drift` and the
widening; it saturates at `u64::MAX` rather than wrapping. -/
theorem aged_grows {s r : Sample} {taken stamped : Moment} (h : s.Valid) (ht : taken.Valid)
    (hs : stamped.Valid) (read : aged s taken stamped = some r) :
    ∃ w, widening taken stamped = some w ∧ s.bound ≤ r.bound ∧
      r.bound ≤ s.bound + drift (elapsed taken stamped) + w := by
  obtain ⟨w, told, _, hw, rfl⟩ := aged_of_some ht hs read
  refine ⟨w, told, ?_⟩
  unfold Moment.Valid at ht hs
  simp only [Sample.Valid, drift, driftAt, maxDriftPpb, ρ, elapsed, u64Max] at *
  omega

/-- A5 and A6 over the span `aged` ages a sample across. -/
private theorem aged_span {taken stamped : Moment} {τ₀ τ₁ : Int} (ht : taken.Valid)
    (hs : stamped.Valid) (later : taken.unslewed ≤ stamped.unslewed) (a6 : A6 taken stamped τ₀ τ₁)
    (a5 : A5 (stamped.unslewed - taken.unslewed) a6.counted)
    (seen : a6.Seen (drift (stamped.unslewed - taken.unslewed))) :
    elapsed taken stamped = stamped.unslewed - taken.unslewed ∧
      (a6.counted - elapsed taken stamped ≤ drift (elapsed taken stamped) ∧
        elapsed taken stamped - a6.counted ≤ drift (elapsed taken stamped)) ∧
      -drift (elapsed taken stamped) ≤ τ₁ - τ₀ - elapsed taken stamped ∧
      τ₁ - τ₀ - elapsed taken stamped ≤ drift (elapsed taken stamped) +
        max (stamped.wall - taken.wall - slewedElapsed taken stamped)
          (slewedElapsed taken stamped - (stamped.wall - taken.wall)) +
        (taken.uncertainty + stamped.uncertainty) := by
  have he : elapsed taken stamped = stamped.unslewed - taken.unslewed := by
    simp only [elapsed]; omega
  have within := a5_within (Int.sub_nonneg_of_le later)
    (by unfold Moment.Valid at ht hs; omega) a5
  rw [← he] at within seen
  exact ⟨he, within, ahead_within (G := drift (elapsed taken stamped)) a6 seen within⟩

/-- G2's step through `aged`, for a sample whose lower end a pause may have
cut short. Under A6 from the request to `stamped`, with its pause seen and A5
of the time counted, both asked only of a span with no change in the time
suspended: if actual time less the wall clock at the request was no higher
than the sample's upper end, and no more than `missed` below its lower one,
with `missed` no longer than the pause, the aged range holds the actual offset
at `stamped`. The actual offset must fit an `i64`; a saturated bound then
covers every `i64`. -/
theorem aged_contains_short {s r : Sample} {taken stamped : Moment} {τ₀ τ₁ missed : Int}
    (h : s.Valid) (ht : taken.Valid) (hs : stamped.Valid)
    (later : taken.unslewed ≤ stamped.unslewed) (a6 : A6 taken stamped τ₀ τ₁)
    (a5 : ¬taken.suspendedBefore stamped → A5 (stamped.unslewed - taken.unslewed) a6.counted)
    (seen : ¬taken.suspendedBefore stamped → a6.Seen (drift (stamped.unslewed - taken.unslewed)))
    (short : 0 ≤ missed ∧ missed ≤ a6.pause)
    (fits : i64Min ≤ τ₁ - stamped.wall ∧ τ₁ - stamped.wall ≤ i64Max)
    (lower : s.offset - s.bound ≤ τ₀ - taken.wall + missed)
    (upper : τ₀ - taken.wall ≤ s.offset + s.bound)
    (read : aged s taken stamped = some r) : InRange r (τ₁ - stamped.wall) := by
  obtain ⟨w, _, still, hw, rfl⟩ := aged_of_some ht hs read
  obtain ⟨he, within, ahead⟩ := aged_span ht hs later a6 (a5 still) (seen still)
  have split := a6.split
  have hu : 0 ≤ taken.uncertainty + stamped.uncertainty := by
    unfold Moment.Valid at ht hs; omega
  have e0 : 0 ≤ elapsed taken stamped := by rw [he]; omega
  generalize drift (elapsed taken stamped) = G at *
  generalize elapsed taken stamped = e at *
  generalize slewedElapsed taken stamped = c at *
  simp only [Sample.Valid, InRange, clampI64, i64Min, i64Max, u64Max] at *
  omega

/-- The lower end alone: the sample's lower end may be low by the unslewed time
it is aged over, less its drift. -/
theorem aged_lower {s r : Sample} {taken stamped : Moment} {τ : Int} (h : s.Valid)
    (ht : taken.Valid) (hs : stamped.Valid) (later : taken.unslewed ≤ stamped.unslewed)
    (fits : i64Min ≤ τ - stamped.wall)
    (lower : s.offset - s.bound + elapsed taken stamped - drift (elapsed taken stamped) ≤
      τ - taken.wall)
    (read : aged s taken stamped = some r) : r.offset - r.bound ≤ τ - stamped.wall := by
  obtain ⟨w, _, _, hw, rfl⟩ := aged_of_some ht hs read
  have he : elapsed taken stamped = stamped.unslewed - taken.unslewed := by
    simp only [elapsed]; omega
  have hu : 0 ≤ taken.uncertainty + stamped.uncertainty := by
    unfold Moment.Valid at ht hs; omega
  have e0 : 0 ≤ elapsed taken stamped := by rw [he]; omega
  have nonneg : 0 ≤ drift (elapsed taken stamped) := by
    have := Int.mul_nonneg e0 (show (0 : Int) ≤ maxDriftPpb by decide)
    unfold drift driftAt u64Max
    omega
  generalize drift (elapsed taken stamped) = G at *
  generalize elapsed taken stamped = el at *
  generalize slewedElapsed taken stamped = c at *
  simp only [Sample.Valid, clampI64, i64Min, i64Max, u64Max] at *
  omega

/-- The upper end alone, on any scale `e` behind actual time. -/
theorem aged_upper {s r : Sample} {taken stamped : Moment} {τ₀ τ₁ e : Int} (h : s.Valid)
    (ht : taken.Valid) (hs : stamped.Valid) (later : taken.unslewed ≤ stamped.unslewed)
    (a6 : A6 taken stamped τ₀ τ₁)
    (a5 : ¬taken.suspendedBefore stamped → A5 (stamped.unslewed - taken.unslewed) a6.counted)
    (seen : ¬taken.suspendedBefore stamped → a6.Seen (drift (stamped.unslewed - taken.unslewed)))
    (fits : τ₁ - e - stamped.wall ≤ i64Max)
    (upper : τ₀ - e - taken.wall ≤ s.offset + s.bound)
    (read : aged s taken stamped = some r) : τ₁ - e - stamped.wall ≤ r.offset + r.bound := by
  obtain ⟨w, _, still, hw, rfl⟩ := aged_of_some ht hs read
  obtain ⟨he, within, ahead⟩ := aged_span ht hs later a6 (a5 still) (seen still)
  have split := a6.split
  have hu : 0 ≤ taken.uncertainty + stamped.uncertainty := by
    unfold Moment.Valid at ht hs; omega
  have e0 : 0 ≤ elapsed taken stamped := by rw [he]; omega
  generalize drift (elapsed taken stamped) = G at *
  generalize elapsed taken stamped = el at *
  generalize slewedElapsed taken stamped = c at *
  simp only [Sample.Valid, clampI64, i64Min, i64Max, u64Max] at *
  omega

/-- G2's step through `aged`: if the sample's range held the actual offset
when the request was sent, the aged range holds the actual offset at
`stamped`. -/
theorem aged_contains {s r : Sample} {taken stamped : Moment} {τ₀ τ₁ : Int} (h : s.Valid)
    (ht : taken.Valid) (hs : stamped.Valid) (later : taken.unslewed ≤ stamped.unslewed)
    (a6 : A6 taken stamped τ₀ τ₁)
    (a5 : ¬taken.suspendedBefore stamped → A5 (stamped.unslewed - taken.unslewed) a6.counted)
    (seen : ¬taken.suspendedBefore stamped → a6.Seen (drift (stamped.unslewed - taken.unslewed)))
    (fits : i64Min ≤ τ₁ - stamped.wall ∧ τ₁ - stamped.wall ≤ i64Max)
    (held : InRange s (τ₀ - taken.wall)) (read : aged s taken stamped = some r) :
    InRange r (τ₁ - stamped.wall) :=
  aged_contains_short (missed := 0) h ht hs later a6 a5 seen ⟨Int.le_refl _, a6.paused⟩ fits
    (by rw [Int.add_zero]; exact held.1) held.2 read

/-- Growing by 500 ppm of monotonic time, as before #48, misses actual time
by a nanosecond: over 3,998,000 ns of unslewed time, 4,000,000 ns of actual
time pass, within A5, but the bound grows by 1,999. -/
theorem unslewed_rate_misses :
    ∃ s taken stamped τ₀ τ₁ r, s.Valid ∧ InRange s (τ₀ - taken.wall) ∧
      A5 (stamped.unslewed - taken.unslewed) (τ₁ - τ₀) ∧
      agedBy (· * 500 / 1000000) s taken stamped = some r ∧ ¬ InRange r (τ₁ - stamped.wall) :=
  ⟨⟨0, 0⟩, at' 0 0 0, at' 3998000 3998000 0, 0, 4000000, ⟨0, 1999⟩, by
    simp only [Sample.Valid, InRange, A5, ρ, i64Min, i64Max, u64Max]
    decide⟩

/-- `aged` before #99, with no widening: the system clock's move was taken
back out of the offset and nothing else. -/
def unwidened (s : Sample) (taken stamped : Moment) : Sample :=
  ⟨clampI64 (s.offset + elapsed taken stamped - (stamped.wall - taken.wall)),
    min u64Max (s.bound + drift (elapsed taken stamped))⟩

/-- Without the widening, a pause after the server's stamp is taken out of the
offset and lost. 5 ms pass that only the system clock counts: the range misses
actual time by all of them, and `aged` holds it. -/
theorem unwidened_misses :
    ∃ (s r : Sample) (taken stamped : Moment) (τ₀ τ₁ : Int) (a6 : A6 taken stamped τ₀ τ₁),
      a6.counted = 0 ∧ a6.pause = 5000000 ∧ a6.Seen (drift (elapsed taken stamped)) ∧
      InRange s (τ₀ - taken.wall) ∧ ¬ InRange (unwidened s taken stamped) (τ₁ - stamped.wall) ∧
      aged s taken stamped = some r ∧ InRange r (τ₁ - stamped.wall) :=
  ⟨⟨0, 0⟩, ⟨-5000000, 5000000⟩, at' 0 0 0, ⟨5000000, 0, 0, 0, 0, 0⟩, 0, 5000000,
    ⟨0, 5000000, 0, 5000000, 0, by decide, by decide, by decide, by decide, by decide⟩,
    rfl, rfl, .inr (by decide), by unfold InRange; decide, by unfold InRange; decide, by decide,
    by unfold InRange; decide⟩

end BoundedClock.Aged
