/-!
# Meet

`wall::meet` over ranges of `i128` ends: the later low end and the earlier
high end, or `none` when there are none or two don't overlap. A reading is
where a window of samples' ranges meet, so one sample with a slow round trip
doesn't widen it; `measure` takes the drift where every pair's rate range
meets.
-/

namespace BoundedClock.Meet

def narrow (a b : Int × Int) : Int × Int := (max a.1 b.1, min a.2 b.2)

def meet : List (Int × Int) → Option (Int × Int)
  | [] => none
  | p :: ps =>
    let m := ps.foldl narrow p
    if m.1 ≤ m.2 then some m else none

/-- The range holds `t`. -/
def Holds (t : Int) (p : Int × Int) : Prop := p.1 ≤ t ∧ t ≤ p.2

/-- A test of the low end and one of the high end that every range passes,
where they meet passes, since `max` and `min` each pick one of their two. -/
theorem fold_ends {L H : Int → Prop} :
    ∀ (ps : List (Int × Int)) (acc : Int × Int), L acc.1 ∧ H acc.2 →
      (∀ p ∈ ps, L p.1 ∧ H p.2) → L (ps.foldl narrow acc).1 ∧ H (ps.foldl narrow acc).2
  | [], _, h, _ => h
  | p :: ps, acc, h, all => by
    apply fold_ends ps
    · have hp := all p List.mem_cons_self
      simp only [narrow, Int.max_def, Int.min_def]
      constructor <;> split
      · exact hp.1
      · exact h.1
      · exact h.2
      · exact hp.2
    · exact fun q hq => all q (List.mem_cons_of_mem _ hq)

theorem meet_ends {L H : Int → Prop} {ps : List (Int × Int)} {m : Int × Int}
    (all : ∀ p ∈ ps, L p.1 ∧ H p.2) (h : meet ps = some m) : L m.1 ∧ H m.2 := by
  match ps, all, h with
  | p :: ps, all, h =>
    simp only [meet] at h
    split at h
    · cases h
      exact fold_ends ps p (all p List.mem_cons_self) fun q hq => all q (List.mem_cons_of_mem _ hq)
    · cases h

theorem meet_le {ps : List (Int × Int)} {m : Int × Int} (h : meet ps = some m) : m.1 ≤ m.2 := by
  match ps, h with
  | p :: ps, h =>
    simp only [meet] at h
    split at h
    · cases h; assumption
    · cases h

/-- Ranges that each hold actual time meet, and where they meet holds it. -/
theorem meet_brackets {ps : List (Int × Int)} {t : Int} (nonempty : ps ≠ [])
    (all : ∀ p ∈ ps, Holds t p) : ∃ m, meet ps = some m ∧ Holds t m := by
  match ps, nonempty, all with
  | p :: rest, _, all =>
    have hm := fold_ends (L := (· ≤ t)) (H := (t ≤ ·)) rest p (all p List.mem_cons_self)
      fun x hx => all x (List.mem_cons_of_mem _ hx)
    refine ⟨rest.foldl narrow p, ?_, hm⟩
    have : (rest.foldl narrow p).1 ≤ (rest.foldl narrow p).2 := Int.le_trans hm.1 hm.2
    simp [meet, this]

theorem fold_within :
    ∀ (ps : List (Int × Int)) (acc : Int × Int),
      (acc.1 ≤ (ps.foldl narrow acc).1 ∧ (ps.foldl narrow acc).2 ≤ acc.2) ∧
      ∀ p ∈ ps, p.1 ≤ (ps.foldl narrow acc).1 ∧ (ps.foldl narrow acc).2 ≤ p.2
  | [], acc => by simp
  | x :: xs, acc => by
    have ⟨⟨lo, hi⟩, rest⟩ := fold_within xs (narrow acc x)
    simp only [List.foldl_cons, narrow] at *
    refine ⟨⟨by omega, by omega⟩, fun p hp => ?_⟩
    cases List.mem_cons.mp hp with
    | inl h => subst h; omega
    | inr h => exact rest p h

/-- Where ranges meet, its low end lies in every one of them. -/
theorem meet_within {ps : List (Int × Int)} {m : Int × Int}
    (h : meet ps = some m) : ∀ p ∈ ps, Holds m.1 p := by
  match ps, h with
  | p :: rest, h =>
    simp only [meet] at h
    split at h
    · cases h
      have ⟨⟨lo, hi⟩, within⟩ := fold_within rest p
      intro x hx
      unfold Holds
      cases List.mem_cons.mp hx with
      | inl hx => subst hx; omega
      | inr hx => have := within x hx; omega
    · cases h

/-- Ranges meet exactly when some time lies in all of them. -/
theorem meet_none_iff {ps : List (Int × Int)} (nonempty : ps ≠ []) :
    meet ps = none ↔ ¬ ∃ t, ∀ p ∈ ps, Holds t p := by
  constructor
  · intro hnone ⟨t, ht⟩
    obtain ⟨m, hm, _⟩ := meet_brackets nonempty ht
    rw [hnone] at hm
    cases hm
  · intro hno
    cases hmeet : meet ps with
    | none => rfl
    | some m => exact absurd ⟨m.1, meet_within hmeet⟩ hno

/-- Each end of the fold is some range's. -/
theorem fold_attained (x : Int × Int) (xs : List (Int × Int)) :
    (∃ a ∈ x :: xs, (xs.foldl narrow x).1 = a.1) ∧
      (∃ b ∈ x :: xs, (xs.foldl narrow x).2 = b.2) :=
  fold_ends (L := fun y => ∃ a ∈ x :: xs, y = a.1) (H := fun y => ∃ b ∈ x :: xs, y = b.2) xs x
    ⟨⟨x, List.mem_cons_self, rfl⟩, ⟨x, List.mem_cons_self, rfl⟩⟩
    fun q hq => ⟨⟨q, List.mem_cons_of_mem _ hq, rfl⟩, ⟨q, List.mem_cons_of_mem _ hq, rfl⟩⟩

/-- Where ranges meet starts at one's low end and ends at one's high end, and
lies within all of them. -/
theorem meet_some {ps : List (Int × Int)} {m : Int × Int} (h : meet ps = some m) :
    (∃ a ∈ ps, m.1 = a.1) ∧ (∃ b ∈ ps, m.2 = b.2) ∧ (∀ x ∈ ps, x.1 ≤ m.1 ∧ m.2 ≤ x.2) ∧
      m.1 ≤ m.2 := by
  have le := meet_le h
  cases ps with
  | nil => cases h
  | cons x xs =>
    simp only [meet] at h
    split at h
    · cases h
      have attained := fold_attained x xs
      have ⟨⟨lo, up⟩, within⟩ := fold_within xs x
      refine ⟨attained.1, attained.2, fun y hy => ?_, le⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨lo, up⟩
      · exact within y hy
    · cases h

end BoundedClock.Meet
