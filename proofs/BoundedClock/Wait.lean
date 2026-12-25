import BoundedClock.Guarantees

/-!
# Wait

`wall::wait` calls `now` until a call faults or returns a reading whose
`earliest` is past `u`, sleeping after each reading that isn't. The calls are
modelled as the list the clock would answer, in order, each with its instants.
-/

namespace BoundedClock

open Guarantees

def nanosMax : Nat := 18446744073709551615

/-- `wall::until_past`, in nanoseconds. -/
def untilPast (earliest u : Nat) : Nat := min (u - earliest + 1) nanosMax

/-- One call to `now`: its instants, and the reading or fault it returned. -/
structure Polled (F : Type) where
  inv : Nat
  ret : Nat
  result : Except F Span

/-- One pass of the loop: how long it sleeps on what `now` returned, or `none`
where it resolves. -/
def sleeps {F : Type} (u : Nat) : Except F Span → Option Nat
  | .ok r => if u < r.earliest then none else some (untilPast r.earliest u)
  | .error _ => none

/-- The call a wait for `u` resolves on, `Ok` or `Err` as that call did;
`none` while it's pending. -/
def wait {F : Type} (u : Nat) (calls : List (Polled F)) : Option (Polled F) :=
  calls.find? fun c => (sleeps u c.result).isNone

theorem sleeps_isSome {F : Type} {u : Nat} {x : Except F Span} :
    (sleeps u x).isSome ↔ ∃ r, x = .ok r ∧ r.earliest ≤ u := by
  cases x with
  | error f => simp [sleeps]
  | ok r =>
    simp only [sleeps, Except.ok.injEq, exists_eq_left']
    split <;> simp <;> omega

/-- A wait resolves on the first call that faults or is past `u`: every call
before it returned a reading that wasn't. -/
theorem wait_iff {F : Type} {u : Nat} {calls : List (Polled F)} {c : Polled F} :
    wait u calls = some c ↔ sleeps u c.result = none ∧
      ∃ pre post, calls = pre ++ c :: post ∧
        ∀ b ∈ pre, ∃ r, b.result = .ok r ∧ r.earliest ≤ u := by
  simp only [wait, List.find?_eq_some_iff_append, Option.isNone_iff_eq_none, ← sleeps_isSome,
    Bool.not_eq_true', Option.isNone_eq_false_iff]

/-- G4's core and E1: a wait resolves `Ok` only on a reading strictly past
`u`. -/
theorem wait_sound {F : Type} {u : Nat} {calls : List (Polled F)} {c : Polled F} {r : Span}
    (h : wait u calls = some c) (ok : c.result = .ok r) : u < r.earliest := by
  simpa [ok, sleeps] using (wait_iff.mp h).1

/-- E36: after a fault, no later reading resolves the wait `Ok`. -/
theorem no_ok_after_fault {F : Type} {u : Nat} {pre post : List (Polled F)} {b c : Polled F}
    {f : F} {r : Span} (fault : b.result = .error f) (h : wait u (pre ++ b :: post) = some c)
    (ok : c.result = .ok r) : wait u pre = some c := by
  rw [wait, List.find?_append, Option.or_eq_some_iff] at h
  rcases h with h | ⟨_, h⟩
  · exact h
  · simp [fault, sleeps] at h
    simp [← h, fault] at ok

/-- A wait ends if any call's reading is past `u`. -/
theorem wait_ends {F : Type} {u : Nat} {calls : List (Polled F)}
    (h : ∃ c ∈ calls, ∃ r, c.result = .ok r ∧ u < r.earliest) : (wait u calls).isSome := by
  obtain ⟨c, hc, r, ok, past⟩ := h
  exact List.find?_isSome.mpr ⟨c, hc, by simp [ok, sleeps, past]⟩

/-- E6: a wait for `NANOS_MAX` never resolves `Ok`. -/
theorem wait_max {F : Type} {calls : List (Polled F)} {c : Polled F} {r : Span}
    (nanos : ∀ c ∈ calls, ∀ r, c.result = .ok r → r.earliest ≤ nanosMax)
    (h : wait nanosMax calls = some c) : c.result ≠ .ok r := by
  intro ok
  have := wait_sound h ok
  have := nanos c (List.mem_of_find?_eq_some h) r ok
  omega

/-- A sleep lasts until the reading it followed, aged by it, would be a
nanosecond past `u`. -/
theorem sleeps_past {F : Type} {u ns : Nat} {r : Span} (below : u < nanosMax)
    (h : sleeps (F := F) u (.ok r) = some ns) : r.earliest + ns = u + 1 := by
  simp only [sleeps] at h
  split at h
  · cases h
  · cases h
    unfold untilPast
    omega

/-- The calls one wait makes between its own call at `inv` and its resolution
at `res`; each reading is one the clock served. -/
def Run {F : Type} (served : Call → Prop) (inv res : Nat) (calls : List (Polled F)) : Prop :=
  ∀ c ∈ calls, inv ≤ c.inv ∧ c.inv ≤ c.ret ∧ c.ret ≤ res ∧
      ∀ r, c.result = .ok r → served ⟨c.inv, c.ret, r⟩

/-- G6: a wait that resolves `Err` read that fault during the wait. -/
theorem wait_faulted {F : Type} {served : Call → Prop} {u inv res : Nat}
    {calls : List (Polled F)} {c : Polled F} {f : F} (run : Run served inv res calls)
    (h : wait u calls = some c) (fault : c.result = .error f) :
    ∃ b ∈ calls, inv ≤ b.inv ∧ b.ret ≤ res ∧ b.result = .error f := by
  have mem := List.mem_of_find?_eq_some h
  have := run c mem
  exact ⟨c, mem, this.1, this.2.2.1, fault⟩

/-- The waits `wall::wait` resolves `Ok` on a clock that serves `served`.
The fault type doesn't matter: such a wait read none. -/
def Waits (served : Call → Prop) (w : Guarantees.Wait) : Prop :=
  ∃ inv, ∃ calls : List (Polled Unit), Run served inv w.res calls ∧
    wait w.moment calls = some ⟨w.on.inv, w.on.ret, .ok w.on.reading⟩

theorem waits_resolved {k : Clock} {w : Guarantees.Wait} (h : Waits k.calls w) :
    w.Resolved k := by
  obtain ⟨_, _, run, resolved⟩ := h
  obtain ⟨_, _, ret, served⟩ := run _ (List.mem_of_find?_eq_some resolved)
  exact ⟨served _ rfl, ret, wait_sound resolved rfl⟩

/- E1: a reading at the moment itself leaves the wait pending. -/
example : wait 10 [(⟨0, 1, .ok ⟨10, 20⟩⟩ : Polled Unit)] = none := rfl

/- E36: the fault ends the wait, though the clock recovers past the moment. -/
example : wait 10 [(⟨0, 1, .ok ⟨5, 15⟩⟩ : Polled Unit), ⟨2, 3, .error ()⟩,
    ⟨4, 5, .ok ⟨11, 20⟩⟩] = some ⟨2, 3, .error ()⟩ := rfl

end BoundedClock
