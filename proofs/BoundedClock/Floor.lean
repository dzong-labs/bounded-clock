import BoundedClock.Wait

/-!
# The floor

`Floor` in `wall.rs` raises each raw reading's `earliest` to the highest it
has served, under the lock the raw reading's clock sample is taken under. A
raw reading that ends short of the floor faults, and the floor then stays
faulted until a raw `earliest` reaches it. `NtpClock` resets it when it
clears an inserted leap.

A history is what one clock does under its lock, in order: each raw reading,
with the instant its sample was taken, and each reset. G7 rests on nothing
but the history having no reset. G2 rests on every raw reading since the last
reset having held actual time, so a wrong `earliest` that stays short of
later `latest`s is served on, as `wrong_earliest_is_carried` shows.
-/

namespace BoundedClock.Floor

open Guarantees

structure Floor where
  earliest : Nat
  regressed : Bool
  deriving DecidableEq

/-- `Floor::default()`. -/
def start : Floor := ⟨0, false⟩

/-- A reading, or `ClockFault::Regressed` with its `by`. -/
inductive Served where
  | ok (reading : Span)
  | regressed (short : Nat)
  deriving DecidableEq

/-- `Floor::peek`. -/
def peek (f : Floor) (raw : Span) : Served :=
  if (if f.regressed then raw.earliest else raw.latest) < f.earliest then
    .regressed (f.earliest - raw.earliest)
  else .ok ⟨max raw.earliest f.earliest, raw.latest⟩

/-- `Floor::hold`: the floor after, and what's served. -/
def hold (f : Floor) (raw : Span) : Floor × Served :=
  match peek f raw with
  | .ok r => (⟨r.earliest, false⟩, .ok r)
  | .regressed short => (⟨f.earliest, true⟩, .regressed short)

example : hold ⟨10, false⟩ ⟨5, 15⟩ = (⟨10, false⟩, .ok ⟨10, 15⟩) := by decide
example : hold ⟨10, false⟩ ⟨1, 10⟩ = (⟨10, false⟩, .ok ⟨10, 10⟩) := by decide
example : hold ⟨10, false⟩ ⟨1, 9⟩ = (⟨10, true⟩, .regressed 9) := by decide
example : hold ⟨10, true⟩ ⟨9, 19⟩ = (⟨10, true⟩, .regressed 1) := by decide
example : hold ⟨10, true⟩ ⟨10, 20⟩ = (⟨10, false⟩, .ok ⟨10, 20⟩) := by decide

/-- A floor set by a reading that was wrong: a later one whose `latest` is
past it is served with an `earliest` past actual time, here 5. -/
theorem wrong_earliest_is_carried :
    ∃ r, (hold ⟨10, false⟩ ⟨3, 12⟩).2 = .ok r ∧ ¬ r.Brackets 5 :=
  ⟨⟨10, 12⟩, by decide, by unfold Span.Brackets; decide⟩

theorem peek_ok {f : Floor} {raw r : Span} (h : peek f raw = .ok r) :
    ¬(if f.regressed then raw.earliest else raw.latest) < f.earliest ∧
      r = ⟨max raw.earliest f.earliest, raw.latest⟩ := by
  unfold peek at h
  generalize hx : (if f.regressed then raw.earliest else raw.latest) = x at h ⊢
  split at h
  · cases h
  · rename_i hn
    cases h
    exact ⟨hn, rfl⟩

theorem hold_ok {f : Floor} {raw r : Span} (h : (hold f raw).2 = .ok r) :
    peek f raw = .ok r ∧ (hold f raw).1 = ⟨r.earliest, false⟩ := by
  unfold hold at h ⊢
  split at h <;> rename_i heq <;> simp only [heq] <;> cases h
  exact ⟨rfl, rfl⟩

/-- G1: a served reading is well formed when the raw one is. -/
theorem peek_wellFormed {f : Floor} {raw r : Span} (wf : raw.earliest ≤ raw.latest)
    (h : peek f raw = .ok r) : r.earliest ≤ r.latest := by
  obtain ⟨hn, rfl⟩ := peek_ok h
  dsimp only
  split at hn <;> omega

/-- An unfaulted floor no later than actual time never faults a raw reading
that holds it, and what it serves holds it too. -/
theorem peek_brackets {f : Floor} {raw : Span} {t : Nat} (held : raw.Brackets t)
    (below : f.earliest ≤ t) (clear : f.regressed = false) : ∃ r, peek f raw = .ok r ∧ r.Brackets t := by
  unfold Span.Brackets at held
  refine ⟨⟨max raw.earliest f.earliest, raw.latest⟩, ?_, ?_⟩
  · have reached : ¬(if f.regressed then raw.earliest else raw.latest) < f.earliest := by
      simp only [clear, Bool.false_eq_true, ↓reduceIte]
      omega
    exact ite_eq_right reached
  · unfold Span.Brackets
    dsimp only
    omega

/-- A faulted floor reads again only on a raw reading that needs no floor, so
it holds actual time whenever that one does, whatever the floor was. -/
theorem latched_brackets {f : Floor} {raw r : Span} {t : Nat} (latched : f.regressed = true)
    (held : raw.Brackets t) (h : peek f raw = .ok r) : r.Brackets t := by
  obtain ⟨hn, rfl⟩ := peek_ok h
  simp only [latched, ↓reduceIte] at hn
  unfold Span.Brackets at *
  dsimp only
  omega

theorem hold_floor (f : Floor) (raw : Span) : f.earliest ≤ (hold f raw).1.earliest := by
  unfold hold
  split
  · rename_i r h
    rw [(peek_ok h).2]
    dsimp only
    omega
  · exact Nat.le_refl _

inductive Event where
  | read (raw : Span) (point : Nat)
  | reset
  deriving DecidableEq

def step (f : Floor) : Event → Floor
  | .read raw _ => (hold f raw).1
  | .reset => start

def after (f : Floor) (es : List Event) : Floor := es.foldl step f

theorem floor_never_falls {es : List Event} (f : Floor) (none : Event.reset ∉ es) :
    f.earliest ≤ (after f es).earliest := by
  induction es generalizing f with
  | nil => exact Nat.le_refl _
  | cons e rest ih =>
    have tail := ih (step f e) fun h => none (List.mem_cons_of_mem _ h)
    cases e with
    | read raw p => exact Nat.le_trans (hold_floor f raw) tail
    | reset => exact absurd List.mem_cons_self none

/-- G7's core: with no reset between them, a later served `earliest` is at
least an earlier one, whatever the raw readings were. -/
theorem earliest_never_falls {f : Floor} {raw₁ raw₂ r₁ r₂ : Span} {mid : List Event}
    (none : Event.reset ∉ mid) (h₁ : (hold f raw₁).2 = .ok r₁)
    (h₂ : (hold (after (hold f raw₁).1 mid) raw₂).2 = .ok r₂) : r₁.earliest ≤ r₂.earliest := by
  have floor := floor_never_falls (hold f raw₁).1 none
  rw [(hold_ok h₁).2] at floor h₂
  rw [(peek_ok (hold_ok h₂).1).2]
  exact Nat.le_trans floor (Nat.le_max_right _ _)

/-- Every raw reading holds actual time at its instant, and actual time
doesn't go back from one to the next, but across a reset. `last` is actual
time at the latest reading since a reset. -/
def Honest (τ : Nat → Nat) : Nat → List Event → Prop
  | _, [] => True
  | last, .read raw p :: rest => raw.Brackets (τ p) ∧ last ≤ τ p ∧ Honest τ (τ p) rest
  | _, .reset :: rest => Honest τ 0 rest

/-- G2 and G1 through the floor: an honest clock never faults `Regressed`,
and each reading it serves holds actual time at its instant. -/
theorem honest_reads {τ : Nat → Nat} {pre post : List Event} {raw : Span} {p last : Nat}
    {f : Floor} (below : f.earliest ≤ last) (clear : f.regressed = false)
    (honest : Honest τ last (pre ++ .read raw p :: post)) :
    ∃ r, (hold (after f pre) raw).2 = .ok r ∧ r.Brackets (τ p) ∧ r.earliest ≤ r.latest := by
  induction pre generalizing f last with
  | nil =>
    obtain ⟨held, le, _⟩ := honest
    obtain ⟨r, hr, hb⟩ := peek_brackets held (Nat.le_trans below le) clear
    refine ⟨r, ?_, hb, Nat.le_trans hb.1 hb.2⟩
    simp only [after, List.foldl_nil, hold, hr]
  | cons e rest ih =>
    cases e with
    | read raw' q =>
      obtain ⟨held, le, tail⟩ := honest
      have floor : f.earliest ≤ τ q := Nat.le_trans below le
      obtain ⟨r, hr, hb⟩ := peek_brackets held floor clear
      have next : (hold f raw').1 = ⟨r.earliest, false⟩ := by simp only [hold, hr]
      have := ih (f := (hold f raw').1) (last := τ q) (by rw [next]; exact hb.1)
        (by rw [next]) tail
      exact this
    | reset => exact ih (f := start) (last := 0) (Nat.le_refl _) rfl honest

/-- The calls a clock with history `es` answers with a reading: each took its
sample, under the lock, during the call. -/
def served (es : List Event) (c : Call) : Prop :=
  ∃ i raw p, es[i]? = some (Event.read raw p) ∧ c.inv ≤ p ∧ p ≤ c.ret ∧
    (hold (after start (es.take i)) raw).2 = .ok c.reading

/-- The clock with history `es`, waiting as `wall::wait` does. -/
def clockOf (es : List Event) : Clock where
  calls := served es
  waits := Waits (served es)

/-- The lock orders the samples. -/
def Locked (es : List Event) : Prop :=
  ∀ (i j : Nat) (raw₁ : Span) (p₁ : Nat) (raw₂ : Span) (p₂ : Nat), es[i]? = some (Event.read raw₁ p₁) → es[j]? = some (Event.read raw₂ p₂) →
    i < j → p₁ < p₂

/-- A reset comes between two readings only where actual time went back
between them, as at an inserted leap. -/
def ResetsAtLeaps (τ : Nat → Nat) (es : List Event) : Prop :=
  ∀ (i j : Nat) (raw₁ : Span) (p₁ : Nat) (raw₂ : Span) (p₂ : Nat), es[i]? = some (Event.read raw₁ p₁) → es[j]? = some (Event.read raw₂ p₂) →
    i < j → Event.reset ∈ (es.drop (i + 1)).take (j - (i + 1)) →
    ∃ a b, p₁ ≤ a ∧ a ≤ b ∧ b ≤ p₂ ∧ τ b < τ a

/-- G7: the clock keeps `earliest`. -/
theorem keeps_earliest {τ : Nat → Nat} {es : List Event} (locked : Locked es)
    (leaps : ResetsAtLeaps τ es) : KeepsEarliest τ (clockOf es) := by
  unfold Locked at locked
  unfold ResetsAtLeaps at leaps
  intro c₁ c₂ ⟨i, raw₁, p₁, hi, inv₁, ret₁, h₁⟩ ⟨j, raw₂, p₂, hj, inv₂, ret₂, h₂⟩ apart steady
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have none : Event.reset ∉ (es.drop (i + 1)).take (j - (i + 1)) := by
      intro mem
      obtain ⟨a, b, ha, hab, hb, back⟩ := leaps i j raw₁ p₁ raw₂ p₂ hi hj lt mem
      have := steady a b (by omega) hab (by omega)
      omega
    obtain ⟨il, ie⟩ := List.getElem?_eq_some_iff.mp hi
    have split : es.take j =
        es.take i ++ Event.read raw₁ p₁ :: (es.drop (i + 1)).take (j - (i + 1)) := by
      have sum : j = (i + 1) + (j - (i + 1)) := by omega
      conv => lhs; rw [sum]
      rw [List.take_add, List.take_succ_eq_append_getElem il, ie, List.append_assoc]
      rfl
    have state : after start (es.take j) =
        after (hold (after start (es.take i)) raw₁).1
          ((es.drop (i + 1)).take (j - (i + 1))) := by
      rw [split]
      simp only [after, List.foldl_append, List.foldl_cons, step]
    rw [state] at h₂
    exact earliest_never_falls none h₁ h₂
  · subst eq
    rw [hi] at hj
    cases hj
    have same := h₁.symm.trans h₂
    injection same with same
    rw [same]
    exact Nat.le_refl _
  · have := locked j i raw₂ p₂ raw₁ p₁ hj hi gt
    omega

/-- G1 and G2 for every call of an honest clock. -/
theorem honest_meets {τ : Nat → Nat} {es : List Event} (honest : Honest τ 0 es) :
    Meets τ (clockOf es) := by
  refine ⟨fun c ⟨i, raw, p, hi, inv, ret, h⟩ => ?_, fun _ w => waits_resolved w⟩
  obtain ⟨il, ie⟩ := List.getElem?_eq_some_iff.mp hi
  have split : es = es.take i ++ Event.read raw p :: es.drop (i + 1) := by
    rw [← ie, List.getElem_cons_drop, List.take_append_drop]
  rw [split] at honest
  obtain ⟨r, hr, hb, hw⟩ := honest_reads (f := start) (Nat.le_refl _) rfl honest
  rw [h] at hr
  cases hr
  exact ⟨hw, p, inv, ret, hb⟩

/-- G8 on the floor's clock, however wrong its raw readings: once a wait
resolves, every later reading has its moment passed, until a leap second. -/
theorem waited_stays_passed {τ : Nat → Nat} {es : List Event} {w : Guarantees.Wait} {c : Call}
    (locked : Locked es) (leaps : ResetsAtLeaps τ es) (hw : (clockOf es).waits w)
    (hc : (clockOf es).calls c) (after : w.res ≤ c.inv)
    (noLeap : ∀ a b, w.on.inv ≤ a → a ≤ b → b ≤ c.ret → τ a ≤ τ b) :
    w.moment < c.reading.earliest :=
  (waits_resolved (k := clockOf es) hw).stays_passed (keeps_earliest locked leaps) hc after noLeap

end BoundedClock.Floor
