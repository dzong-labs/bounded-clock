import BoundedClock.Select
import BoundedClock.Sample

/-!
# Vote

`vote` in `src/ntp/select.rs` and the falsetickers `agree` in
`src/ntp/mod.rs` names from it. `vote` fails with `TooFewAnswers` below
`MIN_ANSWERS`, reads each answer's sample as a range, runs `select` on the
ranges and builds the sample between the interval's ends. An answer is a
trueticker when its range holds a point a majority covers, and only a
trueticker's announced leap is heeded.

Written by hand, over `Select`'s model: the edges are any sorted permutation,
and `heeding_any`, a sort and dedup, is any function that keeps exactly the
members of its list.
-/

namespace BoundedClock.Vote

open Select Sample

def minAnswers : Nat := 3

inductive Error where
  | tooFewAnswers (answered : Nat)
  | disagree
  deriving DecidableEq

/-- `range`, in `i128`, which an `i64` offset and a `u64` bound never overflow. -/
def range (s : Sample.Sample) : Range := ⟨s.offset - s.bound, s.offset + s.bound⟩

def ranges (answers : List (Sample.Sample × Option α)) : List Range := answers.map (range ·.1)

structure Vote (α : Type) where
  sample : Sample.Sample
  truetickers : List Bool
  leaps : List α

def announced (answers : List (Sample.Sample × Option α)) (truetickers : List Bool) : List α :=
  (answers.zip truetickers).filterMap fun (a, t) => if t then a.2 else none

def vote (heed : List α → List α) (answers : List (Sample.Sample × Option α)) (es : List Edge) :
    Except Error (Vote α) :=
  if answers.length < minAnswers then .error (.tooFewAnswers answers.length)
  else match select (ranges answers) es with
    | none => .error .disagree
    | some (lo, hi) =>
      let truetickers := (ranges answers).map (holdsAMajorityPoint (ranges answers))
      .ok ⟨sampleBetween lo hi, truetickers, heed (announced answers truetickers)⟩

def falsetickers (names : List β) (truetickers : List Bool) : List β :=
  (names.zip truetickers).filterMap fun (n, t) => if t then none else some n

theorem range_wellFormed {s : Sample.Sample} (h : 0 ≤ s.bound) : (range s).WellFormed := by
  show s.offset - s.bound ≤ s.offset + s.bound
  omega

theorem ranges_wellFormed {answers : List (Sample.Sample × Option α)}
    (valid : ∀ a ∈ answers, a.1.Valid) : ∀ r ∈ ranges answers, r.WellFormed := by
  intro r hr
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
  exact range_wellFormed (valid a ha).2.2.1

theorem covers_range {s : Sample.Sample} {p : Int} : (range s).Covers p = true ↔ InRange s p := by
  simp only [range, Range.Covers, InRange, Bool.and_eq_true]
  exact ⟨fun h => ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩,
    fun h => ⟨decide_eq_true h.1, decide_eq_true h.2⟩⟩

theorem valid_map {marked : List ((Sample.Sample × Option α) × Bool)}
    (valid : ∀ a ∈ marked, a.1.1.Valid) : ∀ a ∈ marked.map (·.1), a.1.Valid := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact valid b hb

theorem vote_too_few {heed : List α → List α} {answers : List (Sample.Sample × Option α)}
    {es : List Edge} (h : answers.length < minAnswers) :
    vote heed answers es = .error (.tooFewAnswers answers.length) := by
  simp [vote, h]

/-- The detectable part of A2's majority. -/
theorem vote_disagree_iff {heed : List α → List α} {answers : List (Sample.Sample × Option α)}
    {es : List Edge} (valid : ∀ a ∈ answers, a.1.Valid) (sorted : es.Pairwise Edge.Le)
    (perm : es.Perm (edges (ranges answers))) (enough : minAnswers ≤ answers.length) :
    vote heed answers es = .error .disagree ↔
      ∀ p, coverage (ranges answers) p < majority (ranges answers) := by
  have wf := ranges_wellFormed valid
  have : ¬ answers.length < minAnswers := Nat.not_lt.mpr enough
  cases hs : select (ranges answers) es with
  | none => simpa [vote, this, hs] using select_none wf sorted perm hs
  | some i =>
    simp only [vote, this, hs, ite_false, reduceCtorEq, false_iff, Classical.not_forall,
      Nat.not_lt]
    exact ⟨i.1, (select_some wf sorted perm hs).1⟩

theorem vote_ok {heed : List α → List α} {answers : List (Sample.Sample × Option α)}
    {es : List Edge} {v : Vote α} (hv : vote heed answers es = .ok v) :
    ∃ lo hi, select (ranges answers) es = some (lo, hi) ∧ v.sample = sampleBetween lo hi ∧
      v.truetickers = (ranges answers).map (holdsAMajorityPoint (ranges answers)) ∧
      v.leaps = heed (announced answers v.truetickers) := by
  unfold vote at hv
  split at hv
  · cases hv
  · split at hv
    · cases hv
    · rename_i lo hi hs
      cases hv
      exact ⟨lo, hi, hs, rfl, rfl, rfl⟩

theorem vote_some {heed : List α → List α} {answers : List (Sample.Sample × Option α)}
    {es : List Edge} {p : Int} (valid : ∀ a ∈ answers, a.1.Valid) (sorted : es.Pairwise Edge.Le)
    (perm : es.Perm (edges (ranges answers))) (enough : minAnswers ≤ answers.length)
    (hp : majority (ranges answers) ≤ coverage (ranges answers) p) :
    ∃ v, vote heed answers es = .ok v := by
  obtain ⟨lo, hi, hs, _⟩ := select_holds (ranges_wellFormed valid) sorted perm hp
  exact ⟨_, by simp [vote, Nat.not_lt.mpr enough, hs]; rfl⟩

/-- `vote`'s sample contains every point a majority of the answers' ranges
cover: `ends_share_a_range` finds one answer whose range holds both ends of
`select`'s interval, which is `Sample.OneRangeHolds`. -/
theorem vote_covers {heed : List α → List α} {answers : List (Sample.Sample × Option α)}
    {es : List Edge} {v : Vote α} {p : Int} (valid : ∀ a ∈ answers, a.1.Valid)
    (sorted : es.Pairwise Edge.Le) (perm : es.Perm (edges (ranges answers)))
    (hv : vote heed answers es = .ok v)
    (hp : majority (ranges answers) ≤ coverage (ranges answers) p) : InRange v.sample p := by
  obtain ⟨lo, hi, hs, hsample, _⟩ := vote_ok hv
  have wf := ranges_wellFormed valid
  obtain ⟨r, hr, clo, chi⟩ := ends_share_a_range wf sorted perm hs
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
  have one : OneRangeHolds lo hi := ⟨a.1, valid a ha, covers_range.mp clo, covers_range.mp chi⟩
  obtain ⟨between⟩ := (select_some wf sorted perm hs).2.2 p hp
  rw [hsample]
  exact sampleBetween_contains one between ‹_›

theorem ranges_marked (marked : List ((Sample.Sample × Option α) × Bool)) :
    (marked.map fun a => (range a.1.1, a.2)).map (·.1) = ranges (marked.map (·.1)) := by
  simp [ranges, Function.comp_def]

/-- G2: under A2's majority, `vote` succeeds and its sample contains the
actual offset `θ`. -/
theorem vote_contains {heed : List α → List α} {marked : List ((Sample.Sample × Option α) × Bool)}
    {es : List Edge} {θ : Int} (valid : ∀ a ∈ marked, a.1.1.Valid)
    (enough : minAnswers ≤ marked.length) (sorted : es.Pairwise Edge.Le)
    (perm : es.Perm (edges (ranges (marked.map (·.1)))))
    (h : MajorityHonest (marked.map fun a => (range a.1.1, a.2)) (·.Covers θ)) :
    ∃ v, vote heed (marked.map (·.1)) es = .ok v ∧ InRange v.sample θ := by
  have valid' := valid_map valid
  have hθ := honest_majority h fun _ hr => hr
  rw [ranges_marked] at hθ
  obtain ⟨v, hv⟩ := vote_some valid' sorted perm (by simpa using enough) hθ
  exact ⟨v, hv, vote_covers valid' sorted perm hv hθ⟩

/-- G2 on `Ntp`'s scale, where `measure_contains` bounds the actual offset
`Θ` in units of `1/q` ns. -/
theorem vote_contains_scaled {heed : List α → List α}
    {marked : List ((Sample.Sample × Option α) × Bool)} {es : List Edge} {q Θ : Int} (hq : 0 < q)
    (valid : ∀ a ∈ marked, a.1.1.Valid) (enough : minAnswers ≤ marked.length)
    (sorted : es.Pairwise Edge.Le) (perm : es.Perm (edges (ranges (marked.map (·.1)))))
    (h : MajorityHonest (marked.map fun a => (range a.1.1, a.2))
      fun r => q * r.lo ≤ Θ ∧ Θ ≤ q * r.hi) :
    ∃ v, vote heed (marked.map (·.1)) es = .ok v ∧
      q * (v.sample.offset - v.sample.bound) ≤ Θ ∧ Θ ≤ q * (v.sample.offset + v.sample.bound) := by
  have valid' := valid_map valid
  have wf := ranges_wellFormed valid'
  rw [← ranges_marked] at perm wf
  obtain ⟨lo, hi, hs, hlo, hhi⟩ := select_contains_scaled hq wf sorted perm h
  rw [ranges_marked] at perm wf hs
  obtain ⟨cl, ch, _⟩ := select_some wf sorted perm hs
  obtain ⟨v, hv⟩ := vote_some valid' sorted perm (by simpa using enough) cl
  obtain ⟨il, _⟩ := vote_covers valid' sorted perm hv cl
  obtain ⟨_, ih⟩ := vote_covers valid' sorted perm hv ch
  have := Int.mul_le_mul_of_nonneg_left il (Int.le_of_lt hq)
  have := Int.mul_le_mul_of_nonneg_left ih (Int.le_of_lt hq)
  exact ⟨v, hv, by omega, by omega⟩

theorem mem_zip_map {l : List γ} {g : γ → δ} :
    ∀ {x}, x ∈ l.zip (l.map g) → x.1 ∈ l ∧ x.2 = g x.1 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    intro x hx
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp
    · exact ⟨List.mem_cons_of_mem _ (ih hx).1, (ih hx).2⟩

theorem truetickers_map {heed : List α → List α} {l : List γ} {f : γ → Sample.Sample × Option α}
    {es : List Edge} {v : Vote α} (hv : vote heed (l.map f) es = .ok v) :
    v.truetickers = l.map fun a => holdsAMajorityPoint (ranges (l.map f)) (range (f a).1) := by
  obtain ⟨_, _, _, _, ht, _⟩ := vote_ok hv
  rw [ht]
  simp [ranges, Function.comp_def]

/-- G2: an honest answer is never flagged a falseticker. -/
theorem honest_trueticker {heed : List α → List α}
    {marked : List ((Sample.Sample × Option α) × Bool)} {es : List Edge} {θ : Int} {v : Vote α}
    (h : MajorityHonest (marked.map fun a => (range a.1.1, a.2)) (·.Covers θ))
    (hv : vote heed (marked.map (·.1)) es = .ok v) :
    ∀ x ∈ marked.zip v.truetickers, x.1.2 = true → x.2 = true := by
  intro x hx honest
  rw [truetickers_map hv] at hx
  obtain ⟨hin, he⟩ := mem_zip_map hx
  rw [he]
  have := honest_not_falseticker h (List.mem_map_of_mem (f := fun a => (range a.1.1, a.2)) hin)
    honest
  rwa [ranges_marked] at this

/-- Leaps are heeded exactly from truetickers' announcements. -/
theorem mem_leaps {heed : List α → List α} {answers : List (Sample.Sample × Option α)}
    {es : List Edge} {v : Vote α} {x : α} (keeps : ∀ l x, x ∈ heed l ↔ x ∈ l)
    (hv : vote heed answers es = .ok v) :
    x ∈ v.leaps ↔ ∃ p ∈ answers.zip v.truetickers, p.1.2 = some x ∧ p.2 = true := by
  obtain ⟨_, _, _, _, _, hl⟩ := vote_ok hv
  rw [hl, keeps, announced, List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, hx⟩
    cases ht : p.2 <;> simp [ht] at hx
    exact ⟨p, hp, hx, ht⟩
  · rintro ⟨p, hp, hx, ht⟩
    exact ⟨p, hp, by simp [ht, hx]⟩

theorem falsetickers_map (l : List γ) (f : γ → β) (g : γ → Bool) :
    falsetickers (l.map f) (l.map g) = (l.filter fun a => !g a).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold falsetickers at ih ⊢
    cases h : g a <;> simp [h, ih]

/-- `agree` names exactly the answers `vote` flags false, in order. -/
theorem agree_names {heed : List α → List α} {named : List (β × (Sample.Sample × Option α))}
    {es : List Edge} {v : Vote α} (hv : vote heed (named.map (·.2)) es = .ok v) :
    falsetickers (named.map (·.1)) v.truetickers =
      (named.filter fun a => !holdsAMajorityPoint (ranges (named.map (·.2))) (range a.2.1)).map
        (·.1) := by
  rw [truetickers_map hv, falsetickers_map]

/-- G2: every name `agree` reports as a falseticker belongs to a dishonest
answer. -/
theorem named_dishonest {heed : List α → List α}
    {marked : List ((β × (Sample.Sample × Option α)) × Bool)} {es : List Edge} {θ : Int}
    {v : Vote α} (h : MajorityHonest (marked.map fun a => (range a.1.2.1, a.2)) (·.Covers θ))
    (hv : vote heed (marked.map (·.1.2)) es = .ok v) :
    ∀ n ∈ falsetickers (marked.map (·.1.1)) v.truetickers, ∃ a ∈ marked, a.1.1 = n ∧ a.2 = false := by
  intro n hn
  rw [truetickers_map hv, falsetickers_map] at hn
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hn
  obtain ⟨hin, hflag⟩ := List.mem_filter.mp ha
  refine ⟨a, hin, rfl, ?_⟩
  cases honest : a.2
  · rfl
  · have := honest_not_falseticker h
      (List.mem_map_of_mem (f := fun a => (range a.1.2.1, a.2)) hin) honest
    simp only [List.map_map, Function.comp_def] at this
    simp [ranges, List.map_map, Function.comp_def, this] at hflag

end BoundedClock.Vote
