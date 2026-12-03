import BoundedClock.Span

/-!
# Behind

A timestamp `a.latest` from another node, whose writer waited past it,
read by an observer as later than its own `latest`: one of the two clocks
is unsound. Stated as its contrapositive: if the writer's clock was sound,
the observer's reading isn't.
-/

namespace BoundedClock

theorem behind_unsound {a w o : Span} {tw to : Nat}
    (hw : w.Brackets tw) (waited : a.latest < w.earliest)
    (after : tw ≤ to) (ahead : o.latest < a.latest) :
    ¬ o.Brackets to := by
  unfold Span.Brackets at *; omega

end BoundedClock
