import BoundedClock.Guarantees

/-!
# Wait

`wall::wait` calls `now` until a call faults or returns a reading whose
`earliest` is past `latest` of the reading waited on, sleeping after each one
that isn't. The calls are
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

/-- One pass of a wait on `r`: how long it sleeps on what `now` returned, or
`none` where it resolves. -/
def sleeps {F : Type} (r : Span) : Except F Span → Option Nat
  | .ok e => if r.latest < e.earliest then none else some (untilPast e.earliest r.latest)
  | .error _ => none

/-- The call a wait on `r` resolves on, `Ok` or `Err` as that call did; `none`
while it's pending. -/
def wait {F : Type} (r : Span) (calls : List (Polled F)) : Option (Polled F) :=
  calls.find? fun c => (sleeps r c.result).isNone

theorem sleeps_isSome {F : Type} {r : Span} {x : Except F Span} :
    (sleeps r x).isSome ↔ ∃ e, x = .ok e ∧ e.earliest ≤ r.latest := by
  cases x with
  | error f => simp [sleeps]
  | ok e =>
    simp only [sleeps, Except.ok.injEq, exists_eq_left']
    split <;> simp <;> omega

/-- A wait resolves on the first call that faults or is past `r.latest`: every
call before it returned a reading that wasn't. -/
theorem wait_iff {F : Type} {r : Span} {calls : List (Polled F)} {c : Polled F} :
    wait r calls = some c ↔ sleeps r c.result = none ∧
      ∃ pre post, calls = pre ++ c :: post ∧
        ∀ b ∈ pre, ∃ e, b.result = .ok e ∧ e.earliest ≤ r.latest := by
  simp only [wait, List.find?_eq_some_iff_append, Option.isNone_iff_eq_none, ← sleeps_isSome,
    Bool.not_eq_true', Option.isNone_eq_false_iff]

/-- G4's core and E1: a wait resolves `Ok` only on a reading strictly past
`r.latest`. -/
theorem wait_sound {F : Type} {r e : Span} {calls : List (Polled F)} {c : Polled F}
    (h : wait r calls = some c) (ok : c.result = .ok e) : r.latest < e.earliest := by
  simpa [ok, sleeps] using (wait_iff.mp h).1

/-- E36: after a fault, no later reading resolves the wait `Ok`. -/
theorem no_ok_after_fault {F : Type} {r e : Span} {pre post : List (Polled F)} {b c : Polled F}
    {f : F} (fault : b.result = .error f) (h : wait r (pre ++ b :: post) = some c)
    (ok : c.result = .ok e) : wait r pre = some c := by
  rw [wait, List.find?_append, Option.or_eq_some_iff] at h
  rcases h with h | ⟨_, h⟩
  · exact h
  · simp [fault, sleeps] at h
    simp [← h, fault] at ok

/-- E6: a wait on a reading that ends at `NANOS_MAX` never resolves `Ok`. -/
theorem wait_max {F : Type} {r e : Span} {calls : List (Polled F)} {c : Polled F}
    (nanos : ∀ c ∈ calls, ∀ e, c.result = .ok e → e.earliest ≤ nanosMax)
    (last : r.latest = nanosMax) (h : wait r calls = some c) : c.result ≠ .ok e := by
  intro ok
  have := wait_sound h ok
  have := nanos c (List.mem_of_find?_eq_some h) e ok
  omega

/-- A sleep lasts until the reading it followed, aged by it, would be a
nanosecond past `r.latest`. -/
theorem sleeps_past {F : Type} {r e : Span} {ns : Nat} (below : r.latest < nanosMax)
    (h : sleeps (F := F) r (.ok e) = some ns) : e.earliest + ns = r.latest + 1 := by
  simp only [sleeps] at h
  split at h
  · cases h
  · cases h
    unfold untilPast
    omega

/-- E5: a first reading past `r.latest` resolves the wait at once. -/
theorem wait_first {F : Type} {r e : Span} {c : Polled F} {rest : List (Polled F)}
    (ok : c.result = .ok e) (past : r.latest < e.earliest) : wait r (c :: rest) = some c := by
  simp [wait, ok, sleeps, past]

/-- A sleep on `e`, and the call after it, end within `e`'s width of
`r.latest`, and A10's `σ`. -/
theorem late_by_the_width {F : Type} {τ : Nat → Nat} {r e : Span} {ns σ : Nat} {b c : Polled F}
    (below : r.latest < nanosMax) (slept : sleeps (F := F) r (.ok e) = some ns)
    (held : τ b.inv ≤ e.latest) (timer : τ c.ret ≤ τ b.inv + ns + σ) :
    τ c.ret ≤ r.latest + (e.latest - e.earliest) + 1 + σ := by
  have := sleeps_past below slept
  omega

/-- G5. `calls n` is what the clock would answer on the loop's `n`th pass. The
wait resolves, and unless it does so on its first call, it does so by the time
actual time is past `r.latest` plus the width of the last reading it slept on,
plus `σ`. Actual time may step back: `held` is all it asks of a reading, and
`passing` only that some pass is past the widest of them. -/
theorem wait_progress {F : Type} {τ : Nat → Nat} {r : Span} {V σ : Nat} {calls : Nat → Polled F}
    (below : r.latest < nanosMax)
    (held : ∀ n e, (calls n).result = .ok e →
      τ (calls n).inv ≤ e.latest ∧ e.latest - e.earliest ≤ V)
    (timer : ∀ n ns, sleeps r (calls n).result = some ns →
      τ (calls (n + 1)).ret ≤ τ (calls n).inv + ns + σ)
    (passing : ∃ n, r.latest + V < τ (calls n).inv) :
    ∃ n, wait r ((List.range (n + 1)).map calls) = some (calls n) ∧
      (n = 0 ∨ ∃ m e, n = m + 1 ∧ (calls m).result = .ok e ∧ e.earliest ≤ r.latest ∧
        τ (calls n).ret ≤ r.latest + (e.latest - e.earliest) + 1 + σ) := by
  obtain ⟨last, late⟩ := passing
  have ends : sleeps r (calls last).result = none := by
    cases ok : (calls last).result with
    | error f => rfl
    | ok e =>
      have := held _ e ok
      have past : r.latest < e.earliest := by omega
      simp [sleeps, past]
  obtain ⟨n, found⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨last, List.mem_range.mpr (Nat.lt_succ_self last),
      Option.isNone_iff_eq_none.mpr ends⟩ :
      ((List.range (last + 1)).find? fun n => (sleeps r (calls n).result).isNone).isSome)
  obtain ⟨stops, _, first⟩ := List.find?_range_eq_some.mp found
  have resolves := Option.isNone_iff_eq_none.mp stops
  have before : ∀ m, m < n → ∃ e, (calls m).result = .ok e ∧ e.earliest ≤ r.latest :=
    fun m lt => sleeps_isSome.mp (by simpa [Option.isSome_iff_ne_none] using first m lt)
  refine ⟨n, wait_iff.mpr ⟨resolves, (List.range n).map calls, [], ?_, ?_⟩, ?_⟩
  · simp [List.range_succ]
  · intro b hb
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hb
    exact before m (List.mem_range.mp hm)
  · cases n with
    | zero => exact .inl rfl
    | succ m =>
      obtain ⟨e, ok, short⟩ := before m (by omega)
      have slept : sleeps (F := F) r (.ok e) = some (untilPast e.earliest r.latest) := by
        simp only [sleeps]
        rw [ite_eq_right (by omega)]
      refine .inr ⟨m, e, rfl, ok, short, ?_⟩
      exact late_by_the_width below slept (held m e ok).1 (timer m _ (ok ▸ slept))

/-- The calls one wait makes between its own call at `inv` and its resolution
at `res`; each reading is one the clock served. -/
def Run {F : Type} (served : Call → Prop) (inv res : Nat) (calls : List (Polled F)) : Prop :=
  ∀ c ∈ calls, inv ≤ c.inv ∧ c.inv ≤ c.ret ∧ c.ret ≤ res ∧
      ∀ r, c.result = .ok r → served ⟨c.inv, c.ret, r⟩

/-- G6: a wait that resolves `Err` read that fault during the wait. -/
theorem wait_faulted {F : Type} {served : Call → Prop} {r : Span} {inv res : Nat}
    {calls : List (Polled F)} {c : Polled F} {f : F} (run : Run served inv res calls)
    (h : wait r calls = some c) (fault : c.result = .error f) :
    ∃ b ∈ calls, inv ≤ b.inv ∧ b.ret ≤ res ∧ b.result = .error f := by
  have mem := List.mem_of_find?_eq_some h
  have := run c mem
  exact ⟨c, mem, this.1, this.2.2.1, fault⟩

/-- The waits `wall::wait` resolves `Ok` on a clock that serves `served`.
The fault type doesn't matter: such a wait read none. -/
def Waits (served : Call → Prop) (w : Guarantees.Wait) : Prop :=
  ∃ inv, ∃ calls : List (Polled Unit), Run served inv w.res calls ∧
    wait w.reading calls = some ⟨w.on.inv, w.on.ret, .ok w.on.reading⟩

theorem waits_resolved {k : Clock} {w : Guarantees.Wait} (h : Waits k.calls w) :
    w.Resolved k := by
  obtain ⟨_, _, run, resolved⟩ := h
  obtain ⟨_, _, ret, served⟩ := run _ (List.mem_of_find?_eq_some resolved)
  exact ⟨served _ rfl, ret, wait_sound resolved rfl⟩

/- E1: a reading at `r.latest` itself leaves the wait pending. -/
example : wait ⟨0, 10⟩ [(⟨0, 1, .ok ⟨10, 20⟩⟩ : Polled Unit)] = none := rfl

/- E36: the fault ends the wait, though the clock recovers past `r.latest`. -/
example : wait ⟨0, 10⟩ [(⟨0, 1, .ok ⟨5, 15⟩⟩ : Polled Unit), ⟨2, 3, .error ()⟩,
    ⟨4, 5, .ok ⟨11, 20⟩⟩] = some ⟨2, 3, .error ()⟩ := rfl

end BoundedClock
