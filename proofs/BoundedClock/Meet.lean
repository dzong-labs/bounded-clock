import BoundedClock.Span

/-!
# Meet

A reading is where a window of samples' spans meet, so one sample with a
slow round trip doesn't widen it.
-/

namespace BoundedClock

/-- Where two spans overlap: the later `earliest` and the earlier `latest`. -/
def narrow (acc x : Span) : Span :=
  ⟨max acc.earliest x.earliest, min acc.latest x.latest⟩

/-- Where every span meets, or `none` when there are none or two don't overlap. -/
def meet : List Span → Option Span
  | [] => none
  | s :: ss =>
    let m := ss.foldl narrow s
    if m.earliest ≤ m.latest then some m else none

/-- Narrowing spans that each contain actual time leaves a span containing it. -/
theorem fold_brackets {t : Nat} :
    ∀ (ss : List Span) (acc : Span),
      acc.Brackets t → (∀ s ∈ ss, s.Brackets t) → (ss.foldl narrow acc).Brackets t
  | [], _, hacc, _ => hacc
  | x :: xs, acc, hacc, sound => by
    apply fold_brackets xs
    · have hx := sound x List.mem_cons_self
      unfold Span.Brackets at *
      simp only [narrow]
      omega
    · exact fun s hs => sound s (List.mem_cons_of_mem _ hs)

/-- Narrowing lies within the starting span and within every span narrowed by. -/
theorem fold_within :
    ∀ (ss : List Span) (acc : Span),
      (acc.earliest ≤ (ss.foldl narrow acc).earliest ∧
        (ss.foldl narrow acc).latest ≤ acc.latest) ∧
      ∀ s ∈ ss, s.earliest ≤ (ss.foldl narrow acc).earliest ∧
        (ss.foldl narrow acc).latest ≤ s.latest
  | [], acc => by simp
  | x :: xs, acc => by
    have ⟨⟨lo, hi⟩, rest⟩ := fold_within xs (narrow acc x)
    simp only [List.foldl_cons, narrow] at *
    refine ⟨⟨by omega, by omega⟩, fun s hs => ?_⟩
    cases List.mem_cons.mp hs with
    | inl h => subst h; omega
    | inr h => exact rest s h

/-- Spans that each contain actual time meet, and where they meet contains it. -/
theorem meet_brackets {ss : List Span} {t : Nat}
    (nonempty : ss ≠ []) (sound : ∀ s ∈ ss, s.Brackets t) :
    ∃ m, meet ss = some m ∧ m.Brackets t := by
  match ss, nonempty, sound with
  | s :: rest, _, sound =>
    have hm := fold_brackets rest s (sound s List.mem_cons_self)
      (fun x hx => sound x (List.mem_cons_of_mem _ hx))
    refine ⟨rest.foldl narrow s, ?_, hm⟩
    have hle : (rest.foldl narrow s).earliest ≤ (rest.foldl narrow s).latest := by
      unfold Span.Brackets at hm; omega
    simp [meet, hle]

/-- Where spans meet, its `earliest` lies in every one of them. -/
theorem meet_within {ss : List Span} {m : Span}
    (h : meet ss = some m) : ∀ s ∈ ss, s.Brackets m.earliest := by
  match ss, h with
  | s :: rest, h =>
    simp only [meet] at h
    split at h
    · rename_i hle
      cases h
      have ⟨⟨lo, hi⟩, within⟩ := fold_within rest s
      intro x hx
      unfold Span.Brackets
      cases List.mem_cons.mp hx with
      | inl hx => subst hx; omega
      | inr hx => have := within x hx; omega
    · cases h

/-- Spans meet exactly when some time lies in all of them. -/
theorem meet_none_iff {ss : List Span} (nonempty : ss ≠ []) :
    meet ss = none ↔ ¬ ∃ t, ∀ s ∈ ss, s.Brackets t := by
  constructor
  · intro hnone ⟨t, ht⟩
    obtain ⟨m, hm, _⟩ := meet_brackets nonempty ht
    rw [hnone] at hm
    cases hm
  · intro hno
    cases hmeet : meet ss with
    | none => rfl
    | some m => exact absurd ⟨m.earliest, meet_within hmeet⟩ hno

end BoundedClock
