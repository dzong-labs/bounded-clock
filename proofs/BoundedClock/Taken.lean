import BoundedClock.Drift

/-!
# A sample read at a later moment

`Taken::range` in `wall.rs` reads a stored sample at a later moment `now`.
Actual time is read off the unslewed clock: the sample's middle moves by the
unslewed time elapsed, and its bound grows by `Drift::grown` of it. The
system clock enters only through the widening, `wall::widening`, which
`Aged.lean` uses too: its move against the monotonic clock, which a time
service slews along with it, plus both moments' uncertainty, joins the bound,
or past `MAX_STEP` and the excused slew is a `Jumped` fault.

A moment is one point on the line it draws, its wall clock at its unslewed
value.

The widening is for A6. Clocks that stop in a pause don't count the actual
time that passed; the system clock does, and shows the pause as a jump
against the monotonic clock. A step with no pause widens the bound without
need.

A suspend the kernel tells of is no pause the widening has to cover. The
kernel only estimates the time slept, so `range` faults across a change in the
time suspended (`range_awake`), and what `range_contains` asks of the system
clock and the unslewed count is asked only of spans without one. A6's pauses
are then those the time suspended doesn't show.
-/

namespace BoundedClock.Taken

open Sample Drift

/-- `Moment`: its system clock, its unslewed clock, its monotonic midpoint,
the gap between its two monotonic reads, and its bounds on the time
suspended. -/
structure Moment where
  wall : Int
  unslewed : Int
  uncertainty : Int
  monotonic : Int
  atMost : Int
  atLeast : Int

/-- `Moment::suspended_before`: the time suspended has certainly changed. -/
def Moment.suspendedBefore (x later : Moment) : Prop :=
  x.atMost < later.atLeast ∨ later.atMost < x.atLeast

instance (x later : Moment) : Decidable (x.suspendedBefore later) := by
  unfold Moment.suspendedBefore; infer_instance

def Moment.Valid (x : Moment) : Prop :=
  0 ≤ x.wall ∧ x.wall ≤ u64Max ∧ 0 ≤ x.unslewed ∧ x.unslewed ≤ u64Max ∧
    0 ≤ x.uncertainty ∧ x.uncertainty ≤ u64Max ∧ 0 ≤ x.monotonic ∧ x.monotonic ≤ u64Max

/-- `Taken`'s `sample` and `at`. -/
structure Taken where
  sample : Sample
  moment : Moment

def maxStep : Int := 10000000

/-- `wall::excused`. -/
def excused (e : Int) : Int := min u64Max (2 * min u64Max (e * 500 / 1000000))

/-- `wall::step`: the widening, or `none` for `Jumped`. -/
def step (jump slack excuse : Int) : Option Int :=
  if maxStep + slack + excuse < max jump (-jump) then none
  else some (min u64Max (min u64Max (max jump (-jump)) + slack))

/-- `self.at.uncertainty.saturating_add(now.uncertainty)`. -/
def slack (taken now : Moment) : Int := min u64Max (taken.uncertainty + now.uncertainty)

/-- `stamped.unslewed.saturating_sub(taken.unslewed)`. -/
def elapsed (taken now : Moment) : Int := max 0 (now.unslewed - taken.unslewed)

/-- `now.monotonic.saturating_sub(self.at.monotonic)`: what the slewed clock
counted. -/
def slewedElapsed (taken now : Moment) : Int := max 0 (now.monotonic - taken.monotonic)

/-- `wall::widening`: what two moments' clocks widen a range by, or `none`
for a fault. -/
def widening (taken now : Moment) : Option Int :=
  if taken.suspendedBefore now then none
  else
    let c := slewedElapsed taken now
    step (now.wall - taken.wall - c) (slack taken now) (excused c)

/-- `Taken::range`, in `i128`, which none of its sums leave. -/
def range (t : Taken) (now : Moment) (g : Drifting) : Option (Int × Int) :=
  (widening t.moment now).map fun widen =>
    let e := elapsed t.moment now
    let center := t.moment.wall + t.sample.offset + e
    let bound := t.sample.bound + grown g e + widen
    (center - bound, center + bound)

/-- No sample is read across a change in the time suspended. -/
theorem range_awake {t : Taken} {now : Moment} {g : Drifting} {p : Int × Int}
    (read : range t now g = some p) : ¬t.moment.suspendedBefore now := by
  intro h
  unfold range widening at read
  rw [ite_eq_left h] at read
  cases read

/-- A moment with no slew: both clocks read the same. -/
def at' (wall unslewed uncertainty : Int) : Moment :=
  ⟨wall, unslewed, uncertainty, unslewed, 0, 0⟩

example : range ⟨⟨100, 7⟩, at' 1000 500 2⟩ (at' 11000 10500 3) unmeasured = some (11082, 11118) := by
  decide

example : range ⟨⟨100, 7⟩, at' 1000 500 2⟩ (at' 1011000 10500 3) unmeasured =
    some (11082 - 1000000, 11118 + 1000000) := by
  decide

example : range ⟨⟨100, 7⟩, at' 1000 500 2⟩ (at' 11001000 500 0) unmeasured = none := by decide

/-- A second passes, of which the system and monotonic clocks, slewed, count
0.9: no jump, and the middle moves by the whole second. -/
example : range ⟨⟨0, 7⟩, at' 0 0 0⟩ ⟨900000000, 1000000000, 0, 900000000, 0, 0⟩ unmeasured =
    some (999499742, 1000500258) := by decide

/-- A suspend of 1 ns faults. -/
example : range ⟨⟨100, 7⟩, at' 1000 500 2⟩ ⟨11001, 10500, 0, 10501, 1, 1⟩ unmeasured = none := by
  decide

/-- What A6 says of the span from `taken` to `now`, as hypotheses. `τ₀` and
`τ₁` are actual time at the instant each moment's unslewed value stands for, the point its line
passes through. Of the actual time between them, the clocks counted
`counted`, and `pause` passed uncounted. Each moment read its system clock at
actual time `read₀` or `read₁`, within its uncertainty of that instant, and
the system clock's error against actual time changed by `stepped` between
the reads, through steps and slew. -/
structure A6 (taken now : Moment) (τ₀ τ₁ : Int) where
  counted : Int
  pause : Int
  read₀ : Int
  read₁ : Int
  stepped : Int
  split : τ₁ - τ₀ = counted + pause
  paused : 0 ≤ pause
  near₀ : read₀ - τ₀ ≤ taken.uncertainty ∧ τ₀ - read₀ ≤ taken.uncertainty
  near₁ : read₁ - τ₁ ≤ now.uncertainty ∧ τ₁ - read₁ ≤ now.uncertainty
  system : now.wall - taken.wall = read₁ - read₀ + stepped

/-- A6's known limitation, which the clock can't observe: within a span that
holds a pause, the system clock moves back, by step or slew, by no more than
the drift allowance over it, `allowance`, less what the monotonic clock,
against which the jump shows, counted beyond the unslewed one. With no
pause, any step is fine. -/
def A6.Seen {taken now : Moment} {τ₀ τ₁ : Int} (h : A6 taken now τ₀ τ₁) (allowance : Int) :
    Prop :=
  h.pause = 0 ∨ -h.stepped + (slewedElapsed taken now - elapsed taken now) ≤ allowance

/-- The saturation part: `step`'s two saturating adds widen by the jump plus
both uncertainties, or `u64::MAX` when that doesn't fit. -/
theorem widen_eq {j s x w : Int} (hs : 0 ≤ s) (h : step j (min u64Max s) x = some w) :
    w = min u64Max (max j (-j) + s) := by
  unfold step at h
  split at h
  · cases h
  · cases h
    unfold u64Max
    omega

/-- A widening is told only of a span with no change in the time suspended,
and is then `step`'s. -/
theorem widening_some {taken now : Moment} {w : Int}
    (hu : 0 ≤ taken.uncertainty + now.uncertainty) (h : widening taken now = some w) :
    ¬taken.suspendedBefore now ∧
      w = min u64Max (max (now.wall - taken.wall - slewedElapsed taken now)
          (-(now.wall - taken.wall - slewedElapsed taken now)) +
        (taken.uncertainty + now.uncertainty)) := by
  unfold widening at h
  split at h
  · cases h
  · rename_i still
    exact ⟨still, widen_eq hu h⟩

/-- The step part: under A6, with the unslewed clock's count within `G` of
the actual time it counted, actual time runs behind the unslewed clock by
no more than `G`, and ahead of it by no more than `G`, the system clock's
jump against the monotonic clock, and both moments' uncertainty. A pause shows in the system
clock's jump; a step with no pause only moves the system clock away from
actual time. -/
theorem ahead_within {taken now : Moment} {τ₀ τ₁ G : Int} (h : A6 taken now τ₀ τ₁)
    (seen : h.Seen G)
    (covers : h.counted - elapsed taken now ≤ G ∧ elapsed taken now - h.counted ≤ G) :
    -G ≤ τ₁ - τ₀ - elapsed taken now ∧
      τ₁ - τ₀ - elapsed taken now ≤ G + max (now.wall - taken.wall - slewedElapsed taken now)
          (slewedElapsed taken now - (now.wall - taken.wall)) +
        (taken.uncertainty + now.uncertainty) := by
  have := h.split; have := h.paused; have := h.near₀; have := h.near₁; have := h.system
  unfold A6.Seen at seen
  omega

/-- G2's step through `Taken::range`: if the sample's range held actual time
at its moment, the unslewed clock's count is within `grown` of the actual
time it counted, and A6 holds with its pause seen, both asked only of a span with no change in
the time suspended, the range read at `now`
holds actual time. That covers a step of the system clock either way, a
pause, both together, and every saturation. Actual time is a `Nanos`. -/
theorem range_contains {t : Taken} {now : Moment} {g : Drifting} {τ₀ τ₁ lo hi : Int}
    (h : A6 t.moment now τ₀ τ₁)
    (seen : ¬t.moment.suspendedBefore now → h.Seen (grown g (elapsed t.moment now)))
    (covers : ¬t.moment.suspendedBefore now →
      h.counted - elapsed t.moment now ≤ grown g (elapsed t.moment now) ∧
        elapsed t.moment now - h.counted ≤ grown g (elapsed t.moment now))
    (nanos : 0 ≤ τ₀ ∧ τ₁ ≤ u64Max) (valid : t.moment.Valid ∧ now.Valid)
    (held : InRange t.sample (τ₀ - t.moment.wall))
    (read : range t now g = some (lo, hi)) : lo ≤ τ₁ ∧ τ₁ ≤ hi := by
  have still := range_awake read
  replace seen := seen still
  replace covers := covers still
  unfold range at read
  generalize hw : widening _ _ = widen at read
  cases widen with
  | none => cases read
  | some w =>
    simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at read
    obtain ⟨rfl, rfl⟩ := read
    have hu : 0 ≤ t.moment.uncertainty + now.uncertainty := by
      unfold Moment.Valid at valid; omega
    have hw := (widening_some hu hw).2
    have e0 : 0 ≤ elapsed t.moment now := by
      simp only [elapsed]; omega
    have ahead := ahead_within h seen covers
    generalize grown g (elapsed t.moment now) = G at *
    generalize elapsed t.moment now = e at *
    generalize slewedElapsed t.moment now = c at *
    simp only [InRange, u64Max] at *
    omega

/-- `range_contains` under A5 itself, with the drift limit as the allowance,
as before the window measures one, or past its baseline. -/
theorem range_contains_a5 {t : Taken} {now : Moment} {b τ₀ τ₁ lo hi : Int}
    (h : A6 t.moment now τ₀ τ₁) (hb : 0 ≤ b)
    (later : t.moment.unslewed ≤ now.unslewed)
    (a5 : ¬t.moment.suspendedBefore now → A5 (now.unslewed - t.moment.unslewed) h.counted)
    (seen : ¬t.moment.suspendedBefore now → h.Seen (drift (now.unslewed - t.moment.unslewed)))
    (nanos : 0 ≤ τ₀ ∧ τ₁ ≤ u64Max) (valid : t.moment.Valid ∧ now.Valid)
    (held : InRange t.sample (τ₀ - t.moment.wall))
    (read : range t now ⟨maxDriftPpb, b⟩ = some (lo, hi)) : lo ≤ τ₁ ∧ τ₁ ≤ hi := by
  have he : elapsed t.moment now = now.unslewed - t.moment.unslewed := by
    simp only [elapsed]; omega
  have bounds : u64Max ≥ now.unslewed - t.moment.unslewed := by
    unfold Moment.Valid at valid; omega
  have := drift_le_grown hb (Int.sub_nonneg_of_le later)
  refine range_contains h (fun still => ?_) (fun still => ?_) nanos valid held read
  · have seen := seen still
    unfold A6.Seen at seen ⊢
    rw [he] at seen ⊢
    omega
  · have within := a5_within (Int.sub_nonneg_of_le later) bounds (a5 still)
    rw [he]; omega

/-- A6's known limitation, E39 in `docs/assume-guarantee.md`: a move back
past the drift allowance hides a pause. 5 ms pass while the clocks are
stopped, so no drift is allowed; the system clock counts them but is
stepped back 5 ms, and the range misses actual time by all of them. -/
theorem step_back_hides_pause :
    ∃ (t : Taken) (now : Moment) (τ₀ τ₁ : Int) (h : A6 t.moment now τ₀ τ₁),
      h.counted = 0 ∧ h.pause = 5000000 ∧ h.stepped = -5000000 ∧
      InRange t.sample (τ₀ - t.moment.wall) ∧ range t now unmeasured = some (0, 0) ∧ τ₁ ≠ 0 :=
  ⟨⟨⟨0, 0⟩, at' 0 0 0⟩, at' 0 0 0, 0, 5000000,
    ⟨0, 5000000, 0, 5000000, -5000000, by decide, by decide, by decide, by decide, by decide⟩,
    rfl, rfl, rfl, by unfold InRange; decide, by decide, by decide⟩

/-- Why `A6.Seen` takes the clocks' difference off the allowance: a step back
within the drift allowance still hides a pause when the unslewed clock has
used the allowance up by running slow. Over 1,000 s it counts 500 ms short,
and 5 ms of pause pass with the system clock stepped back 5 ms. -/
theorem undercount_hides_step_back :
    ∃ (t : Taken) (now : Moment) (τ₀ τ₁ lo hi : Int) (h : A6 t.moment now τ₀ τ₁),
      A5 (elapsed t.moment now) h.counted ∧ -h.stepped ≤ drift (elapsed t.moment now) ∧
      InRange t.sample (τ₀ - t.moment.wall) ∧ range t now unmeasured = some (lo, hi) ∧
      τ₁ - hi = 4999125 :=
  ⟨⟨⟨0, 0⟩, at' 0 0 0⟩, ⟨1000000000000, 999500000000, 0, 1000000000000, 0, 0⟩, 0,
    1000005000000,
    998999999125, 1000000000875,
    ⟨1000000000000, 5000000, 0, 1000005000000, -5000000,
      by decide, by decide, by decide, by decide, by decide⟩,
    by simp only [A5, ρ]; decide, by decide, by unfold InRange; decide, by decide, by decide⟩

/-- `u64::div_ceil(2)`. -/
def half (u : Int) : Int := (u + 1) / 2

/-- The time suspended, `CLOCK_BOOTTIME` less `CLOCK_MONOTONIC`, as the kernel
holds it at each monotonic instant. -/
structure Suspends where
  total : Int → Int
  /-- The longest a moment's reads of the two clocks are held apart. -/
  gap : Int
  mono : ∀ a b, a ≤ b → total a ≤ total b
  /-- Each suspend adds more than that twice over. One that adds less can't be
  told: none that adds nothing is. -/
  long : ∀ a b, a ≤ b → total b = total a ∨ total a + 2 * gap < total b

/-- The earliest and latest instants of a moment's reads. -/
def lo (n : Moment) : Int := n.monotonic - half n.uncertainty
def hi (n : Moment) : Int := n.monotonic + half n.uncertainty

/-- What the proofs ask of a moment's two values: each errs by no more than
`gap` on the side that could hide a change. `bracket` in `time.rs` gives that,
reading `CLOCK_MONOTONIC` outside `CLOCK_BOOTTIME` on each side. -/
structure Timed (S : Suspends) (n : Moment) : Prop where
  most_le : n.atMost ≤ S.total (lo n) + S.gap
  least_ge : S.total (hi n) - S.gap ≤ n.atLeast

/-- A healthy host never faults: with no suspend from the start of the
sample's moment to the end of the new one, no change is told, however long
either's reads were held apart. -/
theorem never_without_a_suspend {S : Suspends} {r n : Moment}
    (rlo : S.total (lo r) ≤ r.atMost) (rhi : r.atLeast ≤ S.total (hi r))
    (nlo : S.total (lo n) ≤ n.atMost) (nhi : n.atLeast ≤ S.total (hi n))
    (ends : hi r ≤ hi n)
    (starts : lo r ≤ lo n) (same : S.total (hi n) = S.total (lo r)) : ¬r.suspendedBefore n := by
  have := S.mono _ _ starts
  have := S.mono _ _ ends
  unfold Moment.suspendedBefore
  omega

/-- A suspend since a moment is told of every moment read after it, so it
faults each read until a sync takes a newer sample. -/
theorem a_suspend_stays_told {S : Suspends} {r n : Moment} {t : Int} (taken : Timed S r)
    (now : Timed S n) (slept : S.total (lo r) < S.total t) (order : lo r ≤ t) (later : t ≤ hi n) :
    r.suspendedBefore n := by
  have := taken.most_le
  have := now.least_ge
  have := S.mono _ _ later
  unfold Moment.suspendedBefore
  rcases S.long _ _ order with h | h <;> omega

/-- A sample `Taken::range` reads has no more suspended at
the end of the call's moment than at the start of its own. -/
theorem range_never_across_a_suspend {S : Suspends} {t : Taken} {m : Moment}
    {g : Drift.Drifting} {p : Int × Int} (taken : Timed S t.moment)
    (now : Timed S m) (order : lo t.moment ≤ hi m)
    (read : range t m g = some p) :
    S.total (hi m) = S.total (lo t.moment) := by
  have still := range_awake read
  have := taken.most_le
  have := now.least_ge
  have : m.atLeast ≤ t.moment.atMost := by unfold Moment.suspendedBefore at still; omega
  have := S.mono _ _ order
  rcases S.long _ _ order with h | h <;> omega

private def slept : Suspends where
  total t := if t < 1000 then 0 else 500
  gap := 10
  mono _ _ _ := by split <;> split <;> omega
  long _ _ _ := by split <;> split <;> omega

private def before : Moment := ⟨100, 100, 4, 100, 0, 0⟩
private def after : Moment := ⟨2000, 2000, 4, 2000, 500, 500⟩

example : before.suspendedBefore after :=
  a_suspend_stays_told (S := slept) (t := 1000) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (by decide) (by decide) (by decide)

/-- A suspend that meets every hypothesis above: the sample from before it is
refused, and one from after it is read. -/
theorem a_suspend_meets_every_hypothesis :
    Timed slept before ∧ Timed slept after ∧ lo before ≤ hi after ∧
      slept.total (lo before) < slept.total (hi after) ∧
      range ⟨⟨0, 10⟩, before⟩ after unmeasured = none ∧
      (range ⟨⟨0, 10⟩, after⟩ after unmeasured).isSome :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide, by decide, by decide, by decide⟩

end BoundedClock.Taken
