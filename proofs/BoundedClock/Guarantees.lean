import BoundedClock.Span

/-!
# Guarantees

The guarantees of `docs/assume-guarantee.md`, stated over calls rather than
over the code. Instants are physical moments, in order; `τ` gives actual
time at each. A model of the code proves `Meets`, and `Floor.keeps_earliest`
proves G7; every other guarantee here follows from those, with no code in
sight.
-/

namespace BoundedClock.Guarantees

/-- A1 where actual time never goes back: a smeared timescale, or UTC away
from a leap second. `Across.lean` gets `Stays` and `Unreached` across a UTC
leap, which is all the guarantees below need of actual time. -/
def Steady (τ : Nat → Nat) : Prop := ∀ a b, a ≤ b → τ a ≤ τ b

theorem Steady.lt {τ : Nat → Nat} {a b : Nat} (hτ : Steady τ) (h : τ a < τ b) : a < b :=
  Nat.lt_of_not_le fun le => by have := hτ b a le; omega

structure Call where
  inv : Nat
  ret : Nat
  reading : Span

structure Wait where
  moment : Nat
  res : Nat
  on : Call

structure Clock where
  calls : Call → Prop
  waits : Wait → Prop

/-- G1. -/
def WellFormed (c : Call) : Prop := c.reading.earliest ≤ c.reading.latest

/-- G2: the reading brackets actual time at some instant during the call. -/
def Bracketed (τ : Nat → Nat) (c : Call) : Prop :=
  ∃ t, c.inv ≤ t ∧ t ≤ c.ret ∧ c.reading.Brackets (τ t)

/-- How `wall::wait` resolves: on a reading of its own clock, taken before it
resolves, whose `earliest` is past the moment. -/
def Wait.Resolved (k : Clock) (w : Wait) : Prop :=
  k.calls w.on ∧ w.on.ret ≤ w.res ∧ w.moment < w.on.reading.earliest

/-- What a model of the code must prove: G1 and G2 for every call, and every
wait resolved as `wall::wait` resolves. -/
def Meets (τ : Nat → Nat) (k : Clock) : Prop :=
  (∀ c, k.calls c → WellFormed c ∧ Bracketed τ c) ∧ (∀ w, k.waits w → w.Resolved k)

/-- G7, whatever actual time does, leap seconds included.
`Floor.keeps_earliest` proves it. -/
def KeepsEarliest (k : Clock) : Prop :=
  ∀ c₁ c₂, k.calls c₁ → k.calls c₂ → c₁.ret ≤ c₂.inv →
    c₁.reading.earliest ≤ c₂.reading.earliest

def PassedFrom (τ : Nat → Nat) (x t₀ : Nat) : Prop := ∀ t, t₀ ≤ t → x < τ t

/-- The reading brackets actual time at an instant of its call, and from then
on actual time never falls below its `earliest`, even where it steps back. -/
def Stays (τ : Nat → Nat) (c : Call) : Prop :=
  ∃ t, c.inv ≤ t ∧ t ≤ c.ret ∧ c.reading.Brackets (τ t) ∧ ∀ q, t ≤ q → c.reading.earliest ≤ τ q

/-- The reading brackets actual time at an instant of its call, and until then
actual time had never passed its `latest`. -/
def Unreached (τ : Nat → Nat) (c : Call) : Prop :=
  ∃ t, c.inv ≤ t ∧ t ≤ c.ret ∧ c.reading.Brackets (τ t) ∧ ∀ q, q ≤ t → τ q ≤ c.reading.latest

theorem Stays.bracketed {τ : Nat → Nat} {c : Call} (h : Stays τ c) : Bracketed τ c := by
  obtain ⟨t, inv, ret, held, _⟩ := h
  exact ⟨t, inv, ret, held⟩

theorem Stays.of_steady {τ : Nat → Nat} {c : Call} (hτ : Steady τ) (h : Bracketed τ c) :
    Stays τ c := by
  obtain ⟨t, inv, ret, held⟩ := h
  refine ⟨t, inv, ret, held, fun q hq => ?_⟩
  unfold Span.Brackets at held
  have := hτ t q hq
  omega

theorem Unreached.of_steady {τ : Nat → Nat} {c : Call} (hτ : Steady τ) (h : Bracketed τ c) :
    Unreached τ c := by
  obtain ⟨t, inv, ret, held⟩ := h
  refine ⟨t, inv, ret, held, fun q hq => ?_⟩
  unfold Span.Brackets at held
  have := hτ q t hq
  omega

/-- G3: a moment before `earliest` has passed by the time the call returns. -/
theorem passed {τ : Nat → Nat} {c : Call} {x : Nat} (h : Stays τ c)
    (before : x < c.reading.earliest) : PassedFrom τ x c.ret := by
  obtain ⟨m, _, hm, _, stays⟩ := h
  intro t ht
  have := stays t (by omega)
  omega

/-- G3: a moment past `latest` hadn't arrived when the call was made. -/
theorem not_yet {τ : Nat → Nat} {c : Call} {x : Nat} (h : Unreached τ c)
    (after : c.reading.latest < x) : ∀ t, t ≤ c.inv → τ t < x := by
  obtain ⟨m, hm, _, _, until_⟩ := h
  intro t ht
  have := until_ t (by omega)
  omega

/-- G4: a wait resolves only once its moment has passed, strictly. -/
theorem waited_on {τ : Nat → Nat} {k : Clock} {w : Wait} (stays : Stays τ w.on)
    (resolved : w.Resolved k) : PassedFrom τ w.moment w.res := by
  obtain ⟨_, ret, past⟩ := resolved
  intro t ht
  exact passed stays past t (by omega)

/-- G4 where actual time never goes back. -/
theorem waited {τ : Nat → Nat} {k : Clock} {w : Wait} (hτ : Steady τ) (hk : Meets τ k)
    (hw : k.waits w) : PassedFrom τ w.moment w.res :=
  have resolved := hk.2 w hw
  waited_on (Stays.of_steady hτ (hk.1 _ resolved.1).2) resolved

/-- G8 for one wait, resting on G7 but not on G1 or G2. -/
theorem Wait.Resolved.stays_passed {k : Clock} {w : Wait} {c : Call}
    (hw : w.Resolved k) (h7 : KeepsEarliest k) (hc : k.calls c) (after : w.res ≤ c.inv) :
    w.moment < c.reading.earliest := by
  obtain ⟨on, resolved, past⟩ := hw
  have := h7 _ _ on hc (by omega)
  omega

/-- G8: once a wait resolves on a clock that keeps G7, every later reading
on that clock has its moment passed. -/
theorem passed_stays_passed {τ : Nat → Nat} {k : Clock} {w : Wait} {c : Call}
    (hk : Meets τ k) (h7 : KeepsEarliest k) (hw : k.waits w)
    (hc : k.calls c) (after : w.res ≤ c.inv) : w.moment < c.reading.earliest :=
  (hk.2 w hw).stays_passed h7 hc after

/-- G9: a later reading, on any clock on the same timescale, never puts
actual time before an earlier reading's `earliest`. -/
theorem consistent {τ : Nat → Nat} {c₁ c₂ : Call}
    (h₁ : Stays τ c₁) (h₂ : Bracketed τ c₂) (after : c₁.ret ≤ c₂.inv) :
    c₁.reading.earliest ≤ c₂.reading.latest := by
  obtain ⟨t₁, _, ht₁, _, stays⟩ := h₁
  obtain ⟨t₂, ht₂, _, _, hl₂⟩ := h₂
  have := stays t₂ (by omega)
  omega

/-- G10: readings that don't overlap were measured in order, so the first
call began before the second returned. -/
theorem ordered {τ : Nat → Nat} {c₁ c₂ : Call}
    (h₁ : Bracketed τ c₁) (h₂ : Stays τ c₂)
    (apart : c₁.reading.latest < c₂.reading.earliest) : c₁.inv < c₂.ret := by
  obtain ⟨t₁, ht₁, _, _, hl₁⟩ := h₁
  obtain ⟨t₂, _, ht₂, _, stays⟩ := h₂
  refine Nat.lt_of_not_le fun le => ?_
  have := stays t₁ (by omega)
  omega

/-- G10 can't promise more: readings that don't overlap can come from calls
that overlap, since each brackets only one instant of its call. -/
theorem ordered_calls_may_overlap :
    ∃ τ c₁ c₂, Steady τ ∧ Bracketed τ c₁ ∧ Bracketed τ c₂ ∧
      c₁.reading.latest < c₂.reading.earliest ∧ ¬ c₁.ret ≤ c₂.inv :=
  ⟨id, ⟨0, 10, ⟨0, 0⟩⟩, ⟨5, 10, ⟨5, 5⟩⟩, fun _ _ h => h,
    ⟨0, by unfold Span.Brackets; decide⟩, ⟨5, by unfold Span.Brackets; decide⟩,
    by decide, by decide⟩

/-- G11, commit-wait: once `s` has passed, every reading from a call made
afterwards, on any clock on the same timescale, has `latest` past `s`. -/
theorem commit_wait {τ : Nat → Nat} {s t₀ : Nat} {c : Call}
    (p : PassedFrom τ s t₀) (h : Bracketed τ c) (after : t₀ ≤ c.inv) :
    s < c.reading.latest := by
  obtain ⟨t, ht, _, _, hl⟩ := h
  have := p t (by omega)
  omega

/-- G11 turned around, the check a caller makes on a stamp from another
machine: a reading whose `latest` is short of a stamp someone waited out
doesn't bracket actual time. -/
theorem behind {τ : Nat → Nat} {s t₀ : Nat} {c : Call}
    (p : PassedFrom τ s t₀) (after : t₀ ≤ c.inv) (short : c.reading.latest < s) :
    ¬ Bracketed τ c :=
  fun h => by have := commit_wait p h after; omega

/-- G12: a holder that read `latest < x` called before the moment from which
`x` has passed, however the grantor learned that: by a reading (`passed`)
or a wait (`waited`). Actual time may step back between them, as at a
leap. -/
theorem lease_exclusive {τ : Nat → Nat} {holder : Call} {x b₀ : Nat}
    (hh : Bracketed τ holder) (held : holder.reading.latest < x) (granted : PassedFrom τ x b₀) :
    holder.inv < b₀ := by
  obtain ⟨t, ht, _, _, hl⟩ := hh
  refine Nat.lt_of_not_le fun le => ?_
  have := granted t (by omega)
  omega

end BoundedClock.Guarantees
