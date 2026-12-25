import BoundedClock.Floor

/-!
# The cross-check

`CrossCheckClock` in `crosscheck.rs` reads the Linux clock, the primary, and
an `NtpClock`, the reference, and `judge` picks what to serve. Where the two
don't overlap it raises the primary's carry to the distance from the system
clock to the far edge of the reference's reading, plus the kernel's bound, what
the system clock may have slewed since that was read, and the moment's
uncertainty, and serves the reference.

Neither clock is assumed to hold actual time: each theorem says which it takes
as holding it. One floor, `Floor.lean`'s, takes what's served.
-/

namespace BoundedClock.CrossCheck

/-- The readings share no time. -/
def Apart (p r : Span) : Prop := p.latest < r.earliest ∨ r.latest < p.earliest

instance (p r : Span) : Decidable (Apart p r) := by unfold Apart; infer_instance

def width (s : Span) : Nat := s.latest - s.earliest

/-- How far the reading `r` reaches from the system clock's time `wall`. -/
def reach (r : Span) (wall : Nat) : Nat := max (r.latest - wall) (wall - r.earliest)

/-- `Carry::covering`. -/
def covering (carried : Nat) (r : Span) (wall margin : Nat) : Nat :=
  max carried (reach r wall + margin)

/-- The primary's reading: the kernel's bound and the carry either side of the
system clock. -/
def kernel (wall bound carried : Nat) : Span :=
  ⟨wall - (bound + carried), wall + (bound + carried)⟩

structure Judged (F : Type) where
  served : Except F Span
  /-- The reading the primary is widened to cover. -/
  apart : Option Span

/-- `judge`. -/
def judge {F : Type} : Except F Span → Except F Span → Judged F
  | .ok p, .ok r =>
    if Apart p r then ⟨.ok r, some r⟩
    else if width r < width p then ⟨.ok r, none⟩
    else ⟨.ok p, none⟩
  | .ok p, .error _ => ⟨.ok p, none⟩
  | .error _, .ok r => ⟨.ok r, none⟩
  | .error fault, .error _ => ⟨.error fault, none⟩

example : (judge (F := Unit) (.ok ⟨31, 40⟩) (.ok ⟨10, 30⟩)).apart = some ⟨10, 30⟩ := by decide
example : (judge (F := Unit) (.ok ⟨10, 30⟩) (.ok ⟨30, 40⟩)).apart = none := by decide
example : covering 0 ⟨10, 30⟩ 70 5 = 65 := by decide

/-- A carry that reaches `r` covers all of it, whatever the kernel's bound. So
it does however often it's raised again. -/
theorem carried_covers_reference {r : Span} {wall carried : Nat} (reaches : reach r wall ≤ carried)
    (bound : Nat) :
    (kernel wall bound carried).earliest ≤ r.earliest ∧
      r.latest ≤ (kernel wall bound carried).latest := by
  unfold reach kernel at *
  dsimp only
  omega

theorem widen_covers_reference (r : Span) (wall margin bound carried : Nat) :
    (kernel wall bound (covering carried r wall margin)).earliest ≤ r.earliest ∧
      r.latest ≤ (kernel wall bound (covering carried r wall margin)).latest :=
  carried_covers_reference
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_right _ _)) bound

/-- So it holds actual time when the reference did, whatever the kernel's
bound, or when the primary did before it was widened. -/
theorem widened_holds_either {r : Span} {wall margin bound carried t : Nat}
    (held : (kernel wall bound carried).Brackets t ∨ r.Brackets t) :
    (kernel wall bound (covering carried r wall margin)).Brackets t := by
  unfold Span.Brackets kernel covering reach at *
  dsimp only at *
  omega

/-- `x` is no further from zero than `bound`. -/
def Within (x : Int) (bound : Nat) : Prop := -(bound : Int) ≤ x ∧ x ≤ bound

/-- A widened reading holds actual time until the carry is released, however
chrony slews the system clock and whatever it writes as the kernel's bound.

At the disagreement, at actual time `t`, the system clock read `wall`, and was
off by the step left in it, `left`, and an error within `margin`, the kernel's
bound, what it may have slewed since that was read, and the moment's
uncertainty, which is A12 and A6. `r` holds actual time. At a
later reading, at `t'`, it's off by what's left of that step, `left'`, never
more than it was, with any steps since, `stepped`, and an error within the
bound and uncertainty of that reading. -/
theorem widened_holds_actual_time {r : Span} {wall t margin carried : Nat} {left : Int}
    (held : r.Brackets t) (atDisagreement : Within ((wall : Int) - t - left) margin)
    {wall' t' bound' stepped carried' : Nat} {left' : Int}
    (shrinks : ∀ n, Within left n → Within left' (n + stepped))
    (later : Within ((wall' : Int) - t' - left') bound')
    (kept : covering carried r wall margin + stepped ≤ carried') :
    (kernel wall' bound' carried').Brackets t' := by
  have most : Within left (reach r wall + margin) := by
    unfold Span.Brackets Within reach at *
    omega
  have now := shrinks _ most
  unfold Span.Brackets Within kernel covering at *
  dsimp only
  omega

/-- A further step of the system clock, carried whole, keeps the reference's
reading covered. -/
theorem step_keeps_covered {r : Span} {wall stepped step carried : Nat}
    (reaches : reach r wall ≤ carried) (back : wall ≤ stepped + step)
    (forward : stepped ≤ wall + step) (bound : Nat) :
    (kernel stepped bound (carried + step)).earliest ≤ r.earliest ∧
      r.latest ≤ (kernel stepped bound (carried + step)).latest := by
  unfold reach kernel at *
  dsimp only
  omega

/-- Readings that are apart can't both hold one instant: an assumption of one
clock has failed. -/
theorem apart_one_is_wrong {p r : Span} {t : Nat} (apart : Apart p r) :
    ¬(p.Brackets t ∧ r.Brackets t) := by
  unfold Apart Span.Brackets at *
  omega

/-- The primary is widened exactly when the readings are apart, and then the
reference is served. -/
theorem widens_iff_apart {F : Type} {p r : Span} :
    (judge (F := F) (.ok p) (.ok r)).apart.isSome ↔ Apart p r := by
  unfold judge
  by_cases h : Apart p r
  · simp [h]
  · simp only [h, ↓reduceIte, iff_false]
    split <;> simp

theorem apart_serves_reference {F : Type} {p r : Span} (apart : Apart p r) :
    (judge (F := F) (.ok p) (.ok r)).served = .ok r := by
  simp [judge, apart]

/-- A reading served where they overlap is the narrower one. -/
theorem serves_narrower {F : Type} {p r s : Span} (overlap : ¬Apart p r)
    (h : (judge (F := F) (.ok p) (.ok r)).served = .ok s) :
    width s ≤ width p ∧ width s ≤ width r := by
  simp only [judge, overlap, ↓reduceIte] at h
  split at h <;> cases h <;> omega

/-- What's served is one of the two readings. -/
theorem serves_a_reading {F : Type} {p r : Except F Span} {s : Span}
    (h : (judge p r).served = .ok s) : p = .ok s ∨ r = .ok s := by
  cases p with
  | error _ =>
    cases r with
    | error _ => simp [judge] at h
    | ok r => exact .inr (by simpa [judge] using h)
  | ok p =>
    cases r with
    | error _ => exact .inl (by simpa [judge] using h)
    | ok r =>
      simp only [judge] at h
      split at h
      · exact .inr (by simpa using h)
      · split at h
        · exact .inr (by simpa using h)
        · exact .inl (by simpa using h)

/-- G2 for the cross-check, from both clocks' assumptions. -/
theorem served_brackets {F : Type} {p r : Except F Span} {s : Span} {t : Nat}
    (primary : ∀ x, p = .ok x → x.Brackets t) (reference : ∀ x, r = .ok x → x.Brackets t)
    (h : (judge p r).served = .ok s) : s.Brackets t :=
  (serves_a_reading h).elim (primary s) (reference s)

/-- The clock faults only when both do, with the primary's fault. -/
theorem faults_iff_both {F : Type} {p r : Except F Span} {fault : F} :
    (judge p r).served = .error fault ↔ p = .error fault ∧ ∃ other, r = .error other := by
  cases p with
  | error _ => cases r <;> simp [judge]
  | ok p =>
    cases r with
    | error _ => simp [judge]
    | ok r =>
      simp only [judge]
      split
      · simp
      · split <;> simp

/-- The known limitation: a primary that is wrong but overlaps a reference
holding actual time misses it by no more than the reference's width, which is
twice its bound. -/
theorem miss_bounded {p r : Span} {t : Nat} (overlap : ¬Apart p r) (held : r.Brackets t) :
    t ≤ p.latest + width r ∧ p.earliest ≤ t + width r := by
  unfold Apart Span.Brackets width at *
  omega

/-- Such a primary is served, and misses. -/
theorem overlapping_miss_is_served :
    ∃ p r : Span, r.Brackets 5 ∧ ¬p.Brackets 5 ∧
      (judge (F := Unit) (.ok p) (.ok r)).served = .ok p :=
  ⟨⟨8, 9⟩, ⟨0, 10⟩, by unfold Span.Brackets; decide, by unfold Span.Brackets; decide, by rfl⟩

/-- One `now()`: the two raw readings, and the instant they were taken. -/
structure Read (F : Type) where
  primary : Except F Span
  reference : Except F Span
  point : Nat

/-- What the floor is given. -/
def events {F : Type} : List (Read F) → List Floor.Event
  | [] => []
  | x :: rest =>
    match (judge x.primary x.reference).served with
    | .ok s => .read s x.point :: events rest
    | .error _ => events rest

/-- Both clocks hold actual time at each read, which doesn't go back. -/
def Held {F : Type} (τ : Nat → Nat) : Nat → List (Read F) → Prop
  | _, [] => True
  | last, x :: rest =>
    (∀ s, x.primary = .ok s → s.Brackets (τ x.point)) ∧
      (∀ s, x.reference = .ok s → s.Brackets (τ x.point)) ∧
      last ≤ τ x.point ∧ Held τ (τ x.point) rest

theorem honest_earlier {τ : Nat → Nat} {es : List Floor.Event} {early late : Nat}
    (le : early ≤ late) (h : Floor.Honest τ late es) : Floor.Honest τ early es := by
  cases es with
  | nil => trivial
  | cons e rest =>
    cases e with
    | read raw p => exact ⟨h.1, Nat.le_trans le h.2.1, h.2.2⟩
    | reset => exact h

theorem held_earlier {F : Type} {τ : Nat → Nat} {reads : List (Read F)} {early late : Nat}
    (le : early ≤ late) (h : Held τ late reads) : Held τ early reads := by
  cases reads with
  | nil => trivial
  | cons x rest => exact ⟨h.1, h.2.1, Nat.le_trans le h.2.2.1, h.2.2.2⟩

/-- While both clocks hold actual time, what's served is an honest history, so
`Floor.honest_reads` holds of it: the floor never faults `Regressed`, and
each reading served holds actual time. `Floor.earliest_never_falls` needs no
hypothesis, so `earliest` never falls across a switch of clocks either. -/
theorem events_honest {F : Type} {τ : Nat → Nat} {reads : List (Read F)} {last : Nat}
    (held : Held τ last reads) : Floor.Honest τ last (events reads) := by
  induction reads generalizing last with
  | nil => trivial
  | cons x rest ih =>
    obtain ⟨primary, reference, le, tail⟩ := held
    unfold events
    split
    · rename_i s served
      exact ⟨served_brackets primary reference served, le, ih tail⟩
    · exact honest_earlier le (ih tail)

end BoundedClock.CrossCheck
