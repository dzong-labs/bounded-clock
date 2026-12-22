import BoundedClock.Sample

/-!
# Drift

A5 bounds the monotonic clock's drift per unit of actual time, at `ρ`. A
bound grows over monotonic time, which may run that much slow, so
`MAX_DRIFT_PPB` in `wall.rs` is `ρ / (1 − ρ)`, rounded up. Actual time is a
whole nanosecond, as `τ` is in `docs/assume-guarantee.md`.
-/

namespace BoundedClock.Drift

open Sample

/-- `MAX_DRIFT_PPM`. -/
def ρ : Int := 500

/-- `MAX_DRIFT_PPB`. -/
def maxDriftPpb : Int := (ρ * 1000000000 + (1000000 - ρ) - 1) / (1000000 - ρ)

example : maxDriftPpb = 500251 := by decide

/-- `wall::drift_at`. -/
def driftAt (ppb elapsed : Int) : Int := min u64Max ((elapsed * ppb + 999999999) / 1000000000)

/-- `wall::drift`. -/
def drift : Int → Int := driftAt maxDriftPpb

/-- A5 over monotonic time `m` and actual time `d`: `(1 − ρ) d ≤ m ≤ (1 + ρ) d`. -/
def A5 (m d : Int) : Prop := (1000000 - ρ) * d ≤ 1000000 * m ∧ 1000000 * m ≤ (1000000 + ρ) * d

/-- Under A5, actual time moves from monotonic time by no more than `drift`. -/
theorem a5_within {m d : Int} (hm : 0 ≤ m) (hu : m ≤ u64Max) (h : A5 m d) :
    d - m ≤ drift m ∧ m - d ≤ drift m := by
  simp only [A5, drift, driftAt, maxDriftPpb, ρ, u64Max] at *
  omega

end BoundedClock.Drift
