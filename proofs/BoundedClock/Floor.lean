import BoundedClock.Wait

/-!
# The floor

`Floor` in `wall.rs` raises each raw reading's `earliest` to the highest it
has served, under the lock the raw reading's clock sample is taken under. A
raw reading that ends short of the floor faults, and the floor then stays
faulted until a raw `earliest` reaches it. Nothing resets it.

A history is what one clock does under its lock, in order: each raw reading,
with the instant its sample was taken. G7 rests on nothing else. G2 rests on
every raw reading having held actual time, so a wrong `earliest` that stays
short of later `latest`s is served on, as `wrong_earliest_is_carried`
shows.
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

/-- G15: the floor only raises `earliest`, so it widens nothing. -/
theorem peek_capped {f : Floor} {raw r : Span} (capped : raw.Capped)
    (h : peek f raw = .ok r) : r.Capped := by
  obtain ⟨_, rfl⟩ := peek_ok h
  unfold Span.Capped at *
  dsimp only
  omega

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

/-- A raw reading and the instant its sample was taken. -/
abbrev Read := Span × Nat

def after (f : Floor) (es : List Read) : Floor := es.foldl (fun f e => (hold f e.1).1) f

theorem floor_never_falls (es : List Read) (f : Floor) : f.earliest ≤ (after f es).earliest := by
  induction es generalizing f with
  | nil => exact Nat.le_refl _
  | cons e rest ih => exact Nat.le_trans (hold_floor f e.1) (ih _)

/-- G7's core: a later served `earliest` is at least an earlier one, whatever
the raw readings were. -/
theorem earliest_never_falls {f : Floor} {raw₁ raw₂ r₁ r₂ : Span} {mid : List Read}
    (h₁ : (hold f raw₁).2 = .ok r₁)
    (h₂ : (hold (after (hold f raw₁).1 mid) raw₂).2 = .ok r₂) : r₁.earliest ≤ r₂.earliest := by
  have floor := floor_never_falls mid (hold f raw₁).1
  rw [(hold_ok h₁).2] at floor h₂
  rw [(peek_ok (hold_ok h₂).1).2]
  exact Nat.le_trans floor (Nat.le_max_right _ _)

/-- Every raw reading holds actual time at its instant, the instants are in
order, and actual time never again goes back before a reading's `earliest`:
true of a timescale that never goes back, and across a UTC leap by
`Across.earliest_stays_behind`. -/
def Honest (τ : Nat → Nat) : Nat → List Read → Prop
  | _, [] => True
  | last, (raw, p) :: rest =>
    raw.Brackets (τ p) ∧ last ≤ p ∧ (∀ q, p ≤ q → raw.earliest ≤ τ q) ∧ Honest τ p rest

theorem honest_of {τ : Nat → Nat} {es : List Read} {last : Nat}
    (sorted : es.Pairwise fun a b => a.2 ≤ b.2)
    (held : ∀ e ∈ es, e.1.Brackets (τ e.2) ∧ ∀ q, e.2 ≤ q → e.1.earliest ≤ τ q)
    (first : ∀ e ∈ es, last ≤ e.2) : Honest τ last es := by
  induction es generalizing last with
  | nil => exact trivial
  | cons e rest ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sorted
    have here := held e List.mem_cons_self
    exact ⟨here.1, first e List.mem_cons_self, here.2,
      ih tail (fun x hx => held x (List.mem_cons_of_mem _ hx)) head⟩

/-- The floor is behind actual time from `last` on, and only a raw
`earliest`, or an earlier floor, raises it. -/
def Behind (τ : Nat → Nat) (last : Nat) (f : Floor) : Prop := ∀ q, last ≤ q → f.earliest ≤ τ q

/-- G2 and G1 through the floor: an honest clock never faults `Regressed`,
and each reading it serves holds actual time at its instant, and stays behind
it. -/
theorem honest_reads {τ : Nat → Nat} {pre post : List Read} {raw : Span} {p last : Nat}
    {f : Floor} (below : Behind τ last f) (clear : f.regressed = false)
    (honest : Honest τ last (pre ++ (raw, p) :: post)) :
    ∃ r, (hold (after f pre) raw).2 = .ok r ∧ r.Brackets (τ p) ∧ r.earliest ≤ r.latest ∧
      ∀ q, p ≤ q → r.earliest ≤ τ q := by
  induction pre generalizing f last with
  | nil =>
    obtain ⟨held, le, stays, _⟩ := honest
    obtain ⟨r, hr, hb⟩ := peek_brackets held (below p le) clear
    refine ⟨r, ?_, hb, Nat.le_trans hb.1 hb.2, fun q hq => ?_⟩
    · simp only [after, List.foldl_nil, hold, hr]
    · rw [(peek_ok hr).2]
      exact Nat.max_le.mpr ⟨stays q hq, below q (Nat.le_trans le hq)⟩
  | cons e rest ih =>
    obtain ⟨raw', q'⟩ := e
    obtain ⟨held, le, stays, tail⟩ := honest
    obtain ⟨r, hr, _⟩ := peek_brackets held (below q' le) clear
    have next : (hold f raw').1 = ⟨r.earliest, false⟩ := by simp only [hold, hr]
    refine ih (f := (hold f raw').1) (last := q') ?_ (by rw [next]) tail
    intro q hq
    rw [next, (peek_ok hr).2]
    exact Nat.max_le.mpr ⟨stays q hq, below q (Nat.le_trans le hq)⟩

/-- The calls a clock with history `es` answers with a reading: each took its
sample, under the lock, during the call. -/
def served (es : List Read) (c : Call) : Prop :=
  ∃ i raw p, es[i]? = some (raw, p) ∧ c.inv ≤ p ∧ p ≤ c.ret ∧
    (hold (after start (es.take i)) raw).2 = .ok c.reading

/-- The clock with history `es`, waiting as `wall::wait` does. -/
def clockOf (es : List Read) : Clock where
  calls := served es
  waits := Waits (served es)

/-- The lock orders the samples. -/
def Locked (es : List Read) : Prop :=
  ∀ (i j : Nat) (raw₁ : Span) (p₁ : Nat) (raw₂ : Span) (p₂ : Nat),
    es[i]? = some (raw₁, p₁) → es[j]? = some (raw₂, p₂) → i < j → p₁ < p₂

/-- G7: the clock keeps `earliest`. -/
theorem keeps_earliest {es : List Read} (locked : Locked es) : KeepsEarliest (clockOf es) := by
  unfold Locked at locked
  intro c₁ c₂ ⟨i, raw₁, p₁, hi, inv₁, ret₁, h₁⟩ ⟨j, raw₂, p₂, hj, inv₂, ret₂, h₂⟩ apart
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · obtain ⟨il, ie⟩ := List.getElem?_eq_some_iff.mp hi
    have split : es.take j =
        es.take i ++ (raw₁, p₁) :: (es.drop (i + 1)).take (j - (i + 1)) := by
      have sum : j = (i + 1) + (j - (i + 1)) := by omega
      conv => lhs; rw [sum]
      rw [List.take_add, List.take_succ_eq_append_getElem il, ie, List.append_assoc]
      rfl
    have state : after start (es.take j) =
        after (hold (after start (es.take i)) raw₁).1
          ((es.drop (i + 1)).take (j - (i + 1))) := by
      rw [split]
      simp only [after, List.foldl_append, List.foldl_cons]
    rw [state] at h₂
    exact earliest_never_falls h₁ h₂
  · subst eq
    rw [hi] at hj
    cases hj
    have same := h₁.symm.trans h₂
    injection same with same
    rw [same]
    exact Nat.le_refl _
  · have := locked j i raw₂ p₂ raw₁ p₁ hj hi gt
    omega

/-- Every reading an honest clock serves is well formed, and actual time never
again falls below its `earliest`. -/
theorem honest_served {τ : Nat → Nat} {es : List Read} (honest : Honest τ 0 es) {c : Call}
    (h : served es c) : WellFormed c ∧ Stays τ c := by
  obtain ⟨i, raw, p, hi, inv, ret, h⟩ := h
  obtain ⟨il, ie⟩ := List.getElem?_eq_some_iff.mp hi
  have split : es = es.take i ++ (raw, p) :: es.drop (i + 1) := by
    rw [← ie, List.getElem_cons_drop, List.take_append_drop]
  rw [split] at honest
  obtain ⟨r, hr, hb, hw, stays⟩ :=
    honest_reads (f := start) (fun _ _ => Nat.zero_le _) rfl honest
  rw [h] at hr
  cases hr
  exact ⟨hw, p, inv, ret, hb, stays⟩

/-- G1 and G2 for every call of an honest clock. -/
theorem honest_meets {τ : Nat → Nat} {es : List Read} (honest : Honest τ 0 es) :
    Meets τ (clockOf es) :=
  ⟨fun _ h => ⟨(honest_served honest h).1, (honest_served honest h).2.bracketed⟩,
    fun _ w => waits_resolved w⟩

/-- G11 through the floor, on any two honest clocks: once a wait resolves on
one, every later reading of the other has `latest` past the moment. -/
theorem honest_commit_wait {τ : Nat → Nat} {es₁ es₂ : List Read} {w : Guarantees.Wait} {c : Call}
    (h₁ : Honest τ 0 es₁) (h₂ : Honest τ 0 es₂) (hw : (clockOf es₁).waits w)
    (hc : (clockOf es₂).calls c) (after : w.res ≤ c.inv) : w.reading.latest < c.reading.latest := by
  have resolved := waits_resolved (k := clockOf es₁) hw
  exact commit_wait (waited_on (honest_served h₁ resolved.1).2 resolved)
    (honest_served h₂ hc).2.bracketed after

/-- G8 on the floor's clock, however wrong its raw readings: once a wait
resolves, every later reading is past what it waited on. -/
theorem waited_stays_passed {es : List Read} {w : Guarantees.Wait} {c : Call}
    (locked : Locked es) (hw : (clockOf es).waits w) (hc : (clockOf es).calls c)
    (after : w.res ≤ c.inv) : w.reading.latest < c.reading.earliest :=
  (waits_resolved (k := clockOf es) hw).stays_passed (keeps_earliest locked) hc after

end BoundedClock.Floor
