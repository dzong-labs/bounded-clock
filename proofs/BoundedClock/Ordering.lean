import BoundedClock.Span

/-!
# Ordering

The guarantee the clock exists for. A writer stamps `a.latest`, then waits
until a reading `w` has `earliest` past it. Any reading `b` taken after
that, on any node, has a later `latest`.
-/

namespace BoundedClock

theorem ordering {a w b : Span} {tw tb : Nat}
    (hw : w.Brackets tw) (waited : a.latest < w.earliest)
    (after : tw ≤ tb) (hb : b.Brackets tb) :
    a.latest < b.latest := by
  unfold Span.Brackets at *; omega

end BoundedClock
