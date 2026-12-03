import BoundedClock.Span

/-!
# Wait

A wait takes readings until one's `earliest` is past `t`. The readings are
modelled as the list the clock would return, in order.
-/

namespace BoundedClock

/-- The reading a wait for `t` ends on, if any. -/
def wait (reads : List Span) (t : Nat) : Option Span :=
  reads.find? (fun s => t < s.earliest)

/-- A wait ends only on a reading whose `earliest` is past `t`. -/
theorem wait_sound {reads : List Span} {t : Nat} {s : Span}
    (h : wait reads t = some s) : t < s.earliest := by
  simpa using List.find?_some h

/-- A wait ends if any reading's `earliest` passes `t`. -/
theorem wait_ends {reads : List Span} {t : Nat}
    (h : ∃ s ∈ reads, t < s.earliest) : (wait reads t).isSome := by
  obtain ⟨s, hs, ht⟩ := h
  exact List.find?_isSome.mpr ⟨s, hs, by simpa using ht⟩

end BoundedClock
