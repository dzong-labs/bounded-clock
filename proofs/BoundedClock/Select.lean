/-!
# Select

G2's step from the answers of one sync to one interval, as `select` and
`holds_a_majority_point` in `src/ntp/select.rs` compute it. Each answer is a
range of offsets. The interval runs from the lowest to the highest point a
majority of ranges cover, found by sorting the ranges' edges and sweeping
them from each end.

Written by hand: Aeneas can't yet translate these two functions. The sort is
`sort_unstable`, trusted to give some sorted permutation of the edges; the
theorems hold for every one.
-/

namespace BoundedClock.Select

structure Range where
  lo : Int
  hi : Int

def Range.Covers (r : Range) (p : Int) : Bool := decide (r.lo ≤ p) && decide (p ≤ r.hi)

def Range.WellFormed (r : Range) : Prop := r.lo ≤ r.hi

def coverage (rs : List Range) (p : Int) : Nat := rs.countP (·.Covers p)

def majority (rs : List Range) : Nat := rs.length / 2 + 1

structure Edge where
  pos : Int
  high : Bool

/-- The order `(i128, Edge)` sorts by: a low edge before a high one at the
same point, so ranges that touch at a point overlap there (E15). -/
def Edge.Le (e f : Edge) : Prop :=
  e.pos < f.pos ∨ (e.pos = f.pos ∧ (e.high = true → f.high = true))

def edges (rs : List Range) : List Edge :=
  rs.flatMap fun r => [⟨r.lo, false⟩, ⟨r.hi, true⟩]

def weight (opening : Bool) (e : Edge) : Int := if e.high = opening then 1 else -1

def tally (opening : Bool) : List Edge → Int
  | [] => 0
  | e :: es => weight opening e + tally opening es

def reached (opening : Bool) (maj : Nat) : List Edge → Int → Option Int
  | [], _ => none
  | e :: es, count =>
    if (maj : Int) ≤ count + weight opening e then some e.pos
    else reached opening maj es (count + weight opening e)

def select (rs : List Range) (es : List Edge) : Option (Int × Int) := do
  let lo ← reached false (majority rs) es 0
  let hi ← reached true (majority rs) es.reverse 0
  pure (lo, hi)

def holdsAMajorityPoint (rs : List Range) (r : Range) : Bool :=
  ((rs.map (·.lo)).filter (fun x => decide (r.lo ≤ x ∧ x ≤ r.hi)) ++ [r.lo]).any
    fun p => decide (majority rs ≤ coverage rs p)

theorem tally_append (o : Bool) (a b : List Edge) :
    tally o (a ++ b) = tally o a + tally o b := by
  induction a with
  | nil => simp [tally]
  | cons x xs ih => simp only [List.cons_append, tally, ih]; omega

theorem tally_perm (o : Bool) {a b : List Edge} (h : a.Perm b) : tally o a = tally o b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [tally, ih]
  | swap x y l => simp only [tally]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem tally_opening {o : Bool} :
    ∀ {l : List Edge}, (∀ e ∈ l, e.high = o) → 0 ≤ tally o l
  | [], _ => by simp [tally]
  | e :: es, h => by
    have := tally_opening (l := es) fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [tally, weight, h e List.mem_cons_self, ite_true]
    omega

theorem tally_flip : ∀ (l : List Edge), tally false l = -tally true l
  | [] => rfl
  | e :: es => by
    have := tally_flip es
    cases h : e.high <;> simp only [tally, weight, h] <;> simp <;> omega

theorem tally_filter_le {c : Edge → Bool} :
    ∀ {l : List Edge}, (∀ e ∈ l, c e = false → e.high = false) →
      tally false (l.filter c) ≤ tally false l
  | [], _ => by simp [tally]
  | e :: es, h => by
    have := tally_filter_le (l := es) fun x hx => h x (List.mem_cons_of_mem _ hx)
    have he := h e List.mem_cons_self
    cases hc : c e
    · simp [hc, tally, weight, he hc]
      omega
    · simp only [List.filter_cons, hc, ite_true, tally]
      omega

theorem reached_some {o : Bool} {maj : Nat} :
    ∀ {es : List Edge} {count : Int} {v : Int}, count < maj → reached o maj es count = some v →
      ∃ pre e post, es = pre ++ e :: post ∧ e.pos = v ∧ e.high = o ∧
        (∀ j ≤ pre.length, count + tally o (pre.take j) < maj) ∧
        (maj : Int) ≤ count + tally o pre + weight o e
  | [], _, _, _, h => by simp [reached] at h
  | e :: es, count, v, below, h => by
    simp only [reached] at h
    split at h
    · rename_i hit
      cases h
      refine ⟨[], e, es, rfl, rfl, ?_, ?_, by simpa [tally] using hit⟩
      · unfold weight at hit; split at hit <;> first | assumption | omega
      · intro j _; simpa [tally] using below
    · rename_i miss
      obtain ⟨pre, f, post, rfl, hv, ho, hpre, hf⟩ := reached_some (by omega) h
      refine ⟨e :: pre, f, post, rfl, hv, ho, ?_, by simp only [tally] at *; omega⟩
      intro j hj
      cases j with
      | zero => simpa [tally] using below
      | succ j =>
        have := hpre j (by simp at hj; omega)
        simp only [List.take_succ_cons, tally]
        omega

theorem reached_none {o : Bool} {maj : Nat} :
    ∀ {es : List Edge} {count : Int}, count < maj → reached o maj es count = none →
      ∀ j ≤ es.length, count + tally o (es.take j) < maj
  | [], _, below, _, j, _ => by simpa [tally] using below
  | e :: es, count, below, h, j, hj => by
    simp only [reached] at h
    split at h
    · cases h
    · rename_i miss
      cases j with
      | zero => simpa [tally] using below
      | succ j =>
        have := reached_none (by omega) h j (by simp at hj; omega)
        simp only [List.take_succ_cons, tally]
        omega

def before (p : Int) (e : Edge) : Bool :=
  decide (e.pos < p) || (decide (e.pos = p) && !e.high)

theorem before_closed {p : Int} {e f : Edge} (hf : before p f = true) (le : e.Le f) :
    before p e = true := by
  unfold before Edge.Le at *
  cases he : e.high <;> cases hfh : f.high <;> simp_all <;> omega

theorem filter_take {p : Int} :
    ∀ {es : List Edge}, es.Pairwise Edge.Le →
      es.filter (before p) = es.take (es.filter (before p)).length
  | [], _ => rfl
  | e :: es, sorted => by
    rw [List.pairwise_cons] at sorted
    by_cases he : before p e = true
    · simp only [List.filter_cons, he, ite_true, List.length_cons, List.take_succ_cons]
      rw [← filter_take sorted.2]
    · have : es.filter (before p) = [] := List.filter_eq_nil_iff.mpr fun x hx hb =>
        he (before_closed hb (sorted.1 x hx))
      simp [he, this]

theorem tally_range (p : Int) {r : Range} (wf : r.WellFormed) :
    tally false ([(⟨r.lo, false⟩ : Edge), ⟨r.hi, true⟩].filter (before p)) =
      if r.Covers p then 1 else 0 := by
  unfold Range.WellFormed at wf
  simp only [List.filter, before, Range.Covers]
  repeat' split
  all_goals simp_all [tally, weight]
  all_goals omega

theorem tally_before (p : Int) :
    ∀ {rs : List Range}, (∀ r ∈ rs, r.WellFormed) →
      tally false ((edges rs).filter (before p)) = coverage rs p
  | [], _ => by simp [edges, tally, coverage]
  | r :: rs, wf => by
    have ih := tally_before p fun x hx => wf x (List.mem_cons_of_mem _ hx)
    have hr := tally_range p (wf r List.mem_cons_self)
    unfold edges coverage at *
    rw [List.flatMap_cons, List.filter_append, tally_append, hr, ih, List.countP_cons]
    split <;> simp <;> omega

theorem coverage_filter {rs : List Range} {es : List Edge} (wf : ∀ r ∈ rs, r.WellFormed)
    (perm : es.Perm (edges rs)) (p : Int) :
    tally false (es.filter (before p)) = coverage rs p := by
  rw [tally_perm false (perm.filter _), tally_before p wf]

theorem coverage_take {rs : List Range} {es : List Edge} (wf : ∀ r ∈ rs, r.WellFormed)
    (sorted : es.Pairwise Edge.Le) (perm : es.Perm (edges rs)) (p : Int) :
    tally false (es.take (es.filter (before p)).length) = coverage rs p := by
  rw [← filter_take sorted, coverage_filter wf perm]

theorem low_none {rs : List Range} {es : List Edge} (wf : ∀ r ∈ rs, r.WellFormed)
    (sorted : es.Pairwise Edge.Le) (perm : es.Perm (edges rs))
    (h : reached false (majority rs) es 0 = none) (p : Int) : coverage rs p < majority rs := by
  have := reached_none (by unfold majority; omega) h (es.filter (before p)).length
    (List.length_filter_le _ es)
  rw [coverage_take wf sorted perm] at this
  omega

theorem low_some {rs : List Range} {es : List Edge} {v : Int} (wf : ∀ r ∈ rs, r.WellFormed)
    (sorted : es.Pairwise Edge.Le) (perm : es.Perm (edges rs))
    (h : reached false (majority rs) es 0 = some v) :
    majority rs ≤ coverage rs v ∧ ∀ p, majority rs ≤ coverage rs p → v ≤ p := by
  obtain ⟨pre, e, post, rfl, hv, ho, hpre, he⟩ :=
    reached_some (by unfold majority; omega) h
  have sorted' := sorted
  rw [List.pairwise_append, List.pairwise_cons] at sorted'
  obtain ⟨_, ⟨after, _⟩, across⟩ := sorted'
  have before_e : before v e = true := by simp [before, hv, ho]
  refine ⟨?_, fun p hp => ?_⟩
  · have hcov := coverage_filter wf perm v
    have hpre_all : pre.filter (before v) = pre := List.filter_eq_self.mpr fun x hx =>
      before_closed before_e (across x hx e List.mem_cons_self)
    have hpost : ∀ f ∈ post.filter (before v), f.high = false := by
      intro f hf
      rw [List.mem_filter] at hf
      have := after f hf.1
      have hb := hf.2
      unfold Edge.Le at this
      unfold before at hb
      cases hfh : f.high <;> cases heh : e.high <;> simp_all <;> omega
    rw [List.filter_append, List.filter_cons_of_pos before_e, hpre_all, tally_append,
      tally] at hcov
    have := tally_opening hpost
    have hw : weight false e = 1 := by simp [weight, ho]
    omega
  · refine Int.not_lt.mp fun lt => ?_
    have none_after : ∀ f ∈ e :: post, before p f = false := by
      intro f hf
      cases hb : before p f
      · rfl
      · have : before p e = true := by
          cases List.mem_cons.mp hf with
          | inl h => exact h ▸ hb
          | inr h => exact before_closed hb (after f h)
        simp [before, hv, ho] at this
        omega
    have hlen : ((pre ++ e :: post).filter (before p)).length ≤ pre.length := by
      have hnil : (e :: post).filter (before p) = [] :=
        List.filter_eq_nil_iff.mpr fun f hf hb => by simp [none_after f hf] at hb
      rw [List.filter_append, hnil, List.append_nil]
      exact List.length_filter_le _ pre
    have := hpre _ hlen
    rw [← List.take_append_of_le_length hlen, coverage_take wf sorted perm p] at this
    omega

theorem tally_cut_range {c : Int → Bool} (down : ∀ a b, a ≤ b → c b = true → c a = true)
    {r : Range} (wf : r.WellFormed) :
    0 ≤ tally false ([(⟨r.lo, false⟩ : Edge), ⟨r.hi, true⟩].filter (c ·.pos)) := by
  have := down r.lo r.hi wf
  cases hl : c r.lo <;> cases hh : c r.hi <;> simp_all [List.filter, tally, weight]

theorem tally_cut {c : Int → Bool} (down : ∀ a b, a ≤ b → c b = true → c a = true) :
    ∀ {rs : List Range}, (∀ r ∈ rs, r.WellFormed) →
      0 ≤ tally false ((edges rs).filter (c ·.pos))
  | [], _ => by simp [edges, tally]
  | r :: rs, wf => by
    have ih := tally_cut down (rs := rs) fun x hx => wf x (List.mem_cons_of_mem _ hx)
    have hr := tally_cut_range down (wf r List.mem_cons_self)
    unfold edges at *
    rw [List.flatMap_cons, List.filter_append, tally_append]
    omega

theorem prefix_nonneg {rs : List Range} {pre post : List Edge} {c : Int → Bool}
    (wf : ∀ r ∈ rs, r.WellFormed) (perm : (pre ++ post).Perm (edges rs))
    (down : ∀ a b, a ≤ b → c b = true → c a = true)
    (hpre : ∀ e ∈ pre, e.high = true → c e.pos = true)
    (hpost : ∀ e ∈ post, e.high = false → c e.pos = false) :
    0 ≤ tally false pre := by
  have hall := tally_cut down wf
  rw [← tally_perm false (perm.filter _), List.filter_append, tally_append] at hall
  have hle := tally_filter_le (c := (c ·.pos)) (l := pre) fun e he hc => by
    cases hh : e.high
    · rfl
    · simp [hpre e he hh] at hc
  have hhigh : 0 ≤ tally true (post.filter (c ·.pos)) := tally_opening fun e he => by
    rw [List.mem_filter] at he
    cases hh : e.high
    · simp [hpost e he.1 hh] at he
    · rfl
  have := tally_flip (post.filter (c ·.pos))
  omega

/-- The code's running count, `covering`, is a `usize`, so its `-= 1` at a
high edge must never take it below zero. -/
theorem low_count_nonneg {rs : List Range} {es : List Edge} (wf : ∀ r ∈ rs, r.WellFormed)
    (sorted : es.Pairwise Edge.Le) (perm : es.Perm (edges rs)) (j : Nat) :
    0 ≤ tally false (es.take j) := by
  cases hd : es.drop j with
  | nil =>
    have hes : es.take j ++ [] = es := by rw [← hd]; exact List.take_append_drop j es
    exact prefix_nonneg (c := fun _ => true) wf (hes ▸ perm) (by simp) (by simp) (by simp)
  | cons y rest =>
    have hes : es.take j ++ y :: rest = es := by rw [← hd]; exact List.take_append_drop j es
    have hs := sorted
    rw [← hes, List.pairwise_append, List.pairwise_cons] at hs
    obtain ⟨_, ⟨hy, _⟩, cross⟩ := hs
    refine prefix_nonneg (c := fun x => decide (x < if y.high then y.pos + 1 else y.pos))
      wf (hes ▸ perm) ?_ ?_ ?_
    · intro a b hab hb
      simp only [decide_eq_true_eq] at hb ⊢
      omega
    · intro e he hh
      have := cross e he y List.mem_cons_self
      unfold Edge.Le at this
      simp only [decide_eq_true_eq]
      cases hyh : y.high <;> simp [hyh, hh] at this ⊢ <;> omega
    · intro e he hl
      simp only [decide_eq_false_iff_not]
      cases List.mem_cons.mp he with
      | inl h => subst h; simp [hl]
      | inr h =>
        have := hy e h
        unfold Edge.Le at this
        cases hyh : y.high <;> simp [hyh, hl] at this ⊢ <;> omega

def Edge.mirror (e : Edge) : Edge := ⟨-e.pos, !e.high⟩

def Range.mirror (r : Range) : Range := ⟨-r.hi, -r.lo⟩

theorem weight_mirror (e : Edge) : weight false e.mirror = weight true e := by
  cases h : e.high <;> simp [weight, Edge.mirror, h]

theorem reached_mirror {maj : Nat} :
    ∀ (es : List Edge) (count : Int),
      reached true maj es count = (reached false maj (es.map Edge.mirror) count).map (- ·)
  | [], _ => rfl
  | e :: es, count => by
    simp only [reached, List.map_cons, weight_mirror]
    split
    · simp [Edge.mirror]
    · exact reached_mirror es _

theorem tally_mirror : ∀ (l : List Edge), tally true l = tally false (l.map Edge.mirror)
  | [] => rfl
  | e :: es => by simp only [tally, List.map_cons, weight_mirror, tally_mirror es]

theorem edges_mirror (rs : List Range) :
    ((edges rs).map Edge.mirror).Perm (edges (rs.map Range.mirror)) := by
  induction rs with
  | nil => simp [edges]
  | cons r rs ih =>
    simp only [edges, List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append] at ih ⊢
    exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.cons _ ih))

theorem coverage_mirror (rs : List Range) (p : Int) :
    coverage (rs.map Range.mirror) (-p) = coverage rs p := by
  unfold coverage
  rw [List.countP_map]
  congr 1
  funext r
  simp only [Function.comp, Range.Covers, Range.mirror]
  by_cases h₁ : r.lo ≤ p <;> by_cases h₂ : p ≤ r.hi <;> simp [h₁, h₂] <;> omega

theorem mirrored {rs : List Range} {es : List Edge} (wf : ∀ r ∈ rs, r.WellFormed)
    (sorted : es.Pairwise Edge.Le) (perm : es.Perm (edges rs)) :
    (∀ r ∈ rs.map Range.mirror, r.WellFormed) ∧
      (es.reverse.map Edge.mirror).Pairwise Edge.Le ∧
      (es.reverse.map Edge.mirror).Perm (edges (rs.map Range.mirror)) := by
  refine ⟨?_, ?_, ((List.reverse_perm es).trans perm).map _ |>.trans (edges_mirror rs)⟩
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    have := wf x hx
    unfold Range.WellFormed Range.mirror at *
    simp only
    omega
  · rw [List.pairwise_map, List.pairwise_reverse]
    refine sorted.imp fun {a b} h => ?_
    unfold Edge.Le Edge.mirror at *
    cases ha : a.high <;> cases hb : b.high <;> simp_all <;> omega

theorem high_spec {rs : List Range} {es : List Edge} (wf : ∀ r ∈ rs, r.WellFormed)
    (sorted : es.Pairwise Edge.Le) (perm : es.Perm (edges rs)) :
    (reached true (majority rs) es.reverse 0 = none → ∀ p, coverage rs p < majority rs) ∧
    ∀ v, reached true (majority rs) es.reverse 0 = some v →
      majority rs ≤ coverage rs v ∧ ∀ p, majority rs ≤ coverage rs p → p ≤ v := by
  obtain ⟨wf', sorted', perm'⟩ := mirrored wf sorted perm
  have hmaj : majority (rs.map Range.mirror) = majority rs := by simp [majority]
  rw [reached_mirror, ← hmaj]
  constructor
  · intro h p
    rw [Option.map_eq_none_iff] at h
    have := low_none wf' sorted' perm' h (-p)
    rw [coverage_mirror] at this
    exact this
  · intro v h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨cov, least⟩ := low_some wf' sorted' perm' hw
    rw [hmaj] at *
    refine ⟨by rwa [← coverage_mirror, Int.neg_neg], fun p hp => ?_⟩
    have := least (-p) (by rwa [coverage_mirror])
    omega

theorem high_count_nonneg {rs : List Range} {es : List Edge} (wf : ∀ r ∈ rs, r.WellFormed)
    (sorted : es.Pairwise Edge.Le) (perm : es.Perm (edges rs)) (j : Nat) :
    0 ≤ tally true (es.reverse.take j) := by
  obtain ⟨wf', sorted', perm'⟩ := mirrored wf sorted perm
  rw [tally_mirror, List.map_take]
  exact low_count_nonneg wf' sorted' perm' j

theorem select_some {rs : List Range} {es : List Edge} {lo hi : Int}
    (wf : ∀ r ∈ rs, r.WellFormed) (sorted : es.Pairwise Edge.Le) (perm : es.Perm (edges rs))
    (h : select rs es = some (lo, hi)) :
    majority rs ≤ coverage rs lo ∧ majority rs ≤ coverage rs hi ∧
      ∀ p, majority rs ≤ coverage rs p → lo ≤ p ∧ p ≤ hi := by
  simp only [select, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨l, hl, k, hk, rfl, rfl⟩ := h
  obtain ⟨cl, ll⟩ := low_some wf sorted perm hl
  obtain ⟨ch, hh⟩ := (high_spec wf sorted perm).2 k hk
  exact ⟨cl, ch, fun p hp => ⟨ll p hp, hh p hp⟩⟩

/-- A2's detectable part, in the code's majority form: A2 as written asks for a
point covered by `n − f` ranges, not a majority (see `MajorityHonest`). -/
theorem select_none {rs : List Range} {es : List Edge}
    (wf : ∀ r ∈ rs, r.WellFormed) (sorted : es.Pairwise Edge.Le) (perm : es.Perm (edges rs))
    (h : select rs es = none) (p : Int) : coverage rs p < majority rs := by
  cases hl : reached false (majority rs) es 0 with
  | none => exact low_none wf sorted perm hl p
  | some l =>
    cases hk : reached true (majority rs) es.reverse 0 with
    | none =>
      have := (high_spec wf sorted perm).1 hk l
      have := (low_some wf sorted perm hl).1
      omega
    | some k => simp [select, hl, hk] at h

theorem select_holds {rs : List Range} {es : List Edge} {p : Int}
    (wf : ∀ r ∈ rs, r.WellFormed) (sorted : es.Pairwise Edge.Le) (perm : es.Perm (edges rs))
    (hp : majority rs ≤ coverage rs p) :
    ∃ lo hi, select rs es = some (lo, hi) ∧
      ∀ p, majority rs ≤ coverage rs p → lo ≤ p ∧ p ≤ hi := by
  cases hs : select rs es with
  | none => have := select_none wf sorted perm hs p; omega
  | some i => exact ⟨i.1, i.2, rfl, (select_some wf sorted perm hs).2.2⟩

theorem countP_both {p q : Range → Bool} :
    ∀ (l : List Range), l.countP p + l.countP q ≤ l.length + l.countP fun x => p x && q x
  | [] => by simp
  | x :: xs => by
    have := countP_both (p := p) (q := q) xs
    simp only [List.countP_cons, List.length_cons]
    cases hp : p x <;> cases hq : q x <;> simp <;> omega

/-- Each end is covered by a majority, and two majorities of the same list
share a member. `vote` must still map the range back to the sample it came
from, through `range(sample)`, to meet `sample_between`'s hypothesis. -/
theorem ends_share_a_range {rs : List Range} {es : List Edge} {lo hi : Int}
    (wf : ∀ r ∈ rs, r.WellFormed) (sorted : es.Pairwise Edge.Le) (perm : es.Perm (edges rs))
    (h : select rs es = some (lo, hi)) :
    ∃ r ∈ rs, r.Covers lo = true ∧ r.Covers hi = true := by
  obtain ⟨cl, ch, _⟩ := select_some wf sorted perm h
  have := countP_both (p := (·.Covers lo)) (q := (·.Covers hi)) rs
  unfold coverage majority at cl ch
  have pos : 0 < rs.countP fun x => x.Covers lo && x.Covers hi := by omega
  obtain ⟨r, hr, both⟩ := List.countP_pos_iff.mp pos
  exact ⟨r, hr, by simpa using both⟩

/-- A2 as the code assumes it: fewer than half the answers are false, so the
honest ones, marked `true`, each with a range that `holds`, are a majority.
That is narrower than A2 as `docs/assume-guarantee.md` writes it, which allows
any `f < n`, and E12 and E14 expect one or two sources to work; the code needs
`MIN_ANSWERS = 3` and a majority. -/
def MajorityHonest (answers : List (Range × Bool)) (holds : Range → Prop) : Prop :=
  majority (answers.map (·.1)) ≤ answers.countP (·.2) ∧ ∀ a ∈ answers, a.2 = true → holds a.1

theorem honest_majority {answers : List (Range × Bool)} {holds : Range → Prop} {p : Int}
    (h : MajorityHonest answers holds) (covers : ∀ r, holds r → r.Covers p = true) :
    majority (answers.map (·.1)) ≤ coverage (answers.map (·.1)) p := by
  refine Nat.le_trans h.1 ?_
  unfold coverage
  rw [List.countP_map]
  exact List.countP_mono_left fun a ha hh => covers a.1 (h.2 a ha hh)

/-- G2. -/
theorem select_contains {answers : List (Range × Bool)} {es : List Edge} {θ : Int}
    (wf : ∀ r ∈ answers.map (·.1), r.WellFormed) (sorted : es.Pairwise Edge.Le)
    (perm : es.Perm (edges (answers.map (·.1)))) (h : MajorityHonest answers (·.Covers θ)) :
    ∃ lo hi, select (answers.map (·.1)) es = some (lo, hi) ∧ lo ≤ θ ∧ θ ≤ hi := by
  have hθ := honest_majority h fun _ hr => hr
  obtain ⟨lo, hi, hs, between⟩ := select_holds wf sorted perm hθ
  exact ⟨lo, hi, hs, between θ hθ⟩

theorem ediv_le {q x : Int} (hq : 0 < q) : q * (x / q) ≤ x := by
  have := Int.mul_ediv_add_emod x q
  have := Int.emod_nonneg x (b := q) (by omega)
  omega

theorem ediv_between {q x lo hi : Int} (hq : 0 < q) (hlo : q * lo ≤ x) (hhi : x ≤ q * hi) :
    lo ≤ x / q ∧ x / q ≤ hi := by
  have hd := Int.mul_ediv_add_emod x q
  have hr := Int.emod_lt_of_pos x hq
  have := ediv_le (x := x) hq
  refine ⟨Int.not_lt.mp fun h => ?_, Int.not_lt.mp fun h => ?_⟩
  · have := Int.mul_le_mul_of_nonneg_left (show x / q + 1 ≤ lo by omega) (Int.le_of_lt hq)
    rw [Int.mul_add] at this
    omega
  · have := Int.mul_le_mul_of_nonneg_left (show hi + 1 ≤ x / q by omega) (Int.le_of_lt hq)
    rw [Int.mul_add] at this
    omega

/-- G2 on `Ntp`'s scale, where `measure_contains` bounds the
actual offset `Θ` in units of `1/q` ns. -/
theorem select_contains_scaled {answers : List (Range × Bool)} {es : List Edge} {q Θ : Int}
    (hq : 0 < q) (wf : ∀ r ∈ answers.map (·.1), r.WellFormed) (sorted : es.Pairwise Edge.Le)
    (perm : es.Perm (edges (answers.map (·.1))))
    (h : MajorityHonest answers fun r => q * r.lo ≤ Θ ∧ Θ ≤ q * r.hi) :
    ∃ lo hi, select (answers.map (·.1)) es = some (lo, hi) ∧ q * lo ≤ Θ ∧ Θ ≤ q * hi := by
  have floor := honest_majority (p := Θ / q) h fun r ⟨hl, hh⟩ => by
    have := ediv_between hq hl hh
    simp only [Range.Covers, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have ceil := honest_majority (p := -(-Θ / q)) h fun r ⟨hl, hh⟩ => by
    have := ediv_between (x := -Θ) (lo := -r.hi) (hi := -r.lo) hq
      (by rw [Int.mul_neg]; omega) (by rw [Int.mul_neg]; omega)
    simp only [Range.Covers, Bool.and_eq_true, decide_eq_true_eq]
    omega
  obtain ⟨lo, hi, hs, between⟩ := select_holds wf sorted perm floor
  have hf := Int.mul_le_mul_of_nonneg_left (between _ floor).1 (Int.le_of_lt hq)
  have hc := Int.mul_le_mul_of_nonneg_left (between _ ceil).2 (Int.le_of_lt hq)
  have := ediv_le (x := Θ) hq
  have := ediv_le (x := -Θ) hq
  rw [Int.mul_neg] at hc
  exact ⟨lo, hi, hs, by omega, by omega⟩

theorem holds_iff {rs : List Range} {r : Range} (wf : r.WellFormed) :
    holdsAMajorityPoint rs r = true ↔
      ∃ p, r.lo ≤ p ∧ p ≤ r.hi ∧ majority rs ≤ coverage rs p := by
  unfold holdsAMajorityPoint
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hcov⟩
    simp only [List.mem_append, List.mem_filter, List.mem_map, List.mem_singleton,
      decide_eq_true_eq] at hx hcov
    rcases hx with ⟨_, hin⟩ | rfl
    · exact ⟨x, hin.1, hin.2, hcov⟩
    · exact ⟨r.lo, Int.le_refl _, wf, hcov⟩
  · rintro ⟨p, hlo, hhi, hcov⟩
    let lows := (rs.map (·.lo)).filter fun x => decide (r.lo ≤ x ∧ x ≤ p)
    have ne : r.lo :: lows ≠ [] := List.cons_ne_nil _ _
    have hm := List.le_max_of_mem (List.mem_cons_self (a := r.lo) (l := lows))
    have hall : ∀ x ∈ lows, x ≤ (r.lo :: lows).max ne := fun _ hx =>
      List.le_max_of_mem (List.mem_cons_of_mem _ hx)
    have hin := List.mem_cons.mp (List.max_mem ne)
    generalize (r.lo :: lows).max ne = m at hm hall hin
    refine ⟨m, ?_, ?_⟩
    · simp only [List.mem_append, List.mem_filter, List.mem_singleton, decide_eq_true_eq]
      rcases hin with h | h
      · exact Or.inr h
      · left
        simp only [lows, List.mem_filter, decide_eq_true_eq] at h
        exact ⟨h.1, h.2.1, by omega⟩
    · have hmp : m ≤ p := by
        rcases hin with h | h
        · omega
        · simp only [lows, List.mem_filter, decide_eq_true_eq] at h; omega
      rw [decide_eq_true_eq]
      refine Nat.le_trans hcov (List.countP_mono_left fun s hs hc => ?_)
      simp only [Range.Covers, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
      refine ⟨?_, by omega⟩
      by_cases hs' : r.lo ≤ s.lo
      · exact hall s.lo (by simp [lows, List.mem_filter]; exact ⟨⟨s, hs, rfl⟩, hs', hc.1⟩)
      · omega

/-- G2. -/
theorem honest_not_falseticker {answers : List (Range × Bool)} {θ : Int} {a : Range × Bool}
    (h : MajorityHonest answers (·.Covers θ)) (ha : a ∈ answers) (hh : a.2 = true) :
    holdsAMajorityPoint (answers.map (·.1)) a.1 = true := by
  have cov := h.2 a ha hh
  simp only [Range.Covers, Bool.and_eq_true, decide_eq_true_eq] at cov
  exact (holds_iff (by unfold Range.WellFormed; omega)).mpr
    ⟨θ, cov.1, cov.2, honest_majority h fun _ hr => hr⟩

/-- G2 on `Ntp`'s scale. Every honest range covers the floor `Θ / q`, so
that is the majority point each one holds. -/
theorem honest_not_falseticker_scaled {answers : List (Range × Bool)} {q Θ : Int}
    {a : Range × Bool} (hq : 0 < q)
    (h : MajorityHonest answers fun r => q * r.lo ≤ Θ ∧ Θ ≤ q * r.hi)
    (ha : a ∈ answers) (hh : a.2 = true) :
    holdsAMajorityPoint (answers.map (·.1)) a.1 = true := by
  have floor : ∀ r : Range, q * r.lo ≤ Θ ∧ Θ ≤ q * r.hi → r.lo ≤ Θ / q ∧ Θ / q ≤ r.hi :=
    fun _ ⟨hl, hh⟩ => ediv_between hq hl hh
  have cov := floor a.1 (h.2 a ha hh)
  exact (holds_iff (by unfold Range.WellFormed; omega)).mpr
    ⟨Θ / q, cov.1, cov.2, honest_majority h fun r hr => by
      have := floor r hr
      simp only [Range.Covers, Bool.and_eq_true, decide_eq_true_eq]
      omega⟩

/-- E15 shows why a low edge sorts first at a tie: ranges touching at 5 are
covered there by two of three, but sweeping a high edge before the low one
at 5 never counts two at once, and finds no interval. -/
theorem ties_matter :
    select [⟨0, 5⟩, ⟨5, 10⟩, ⟨20, 30⟩]
        [⟨0, false⟩, ⟨5, false⟩, ⟨5, true⟩, ⟨10, true⟩, ⟨20, false⟩, ⟨30, true⟩] = some (5, 5) ∧
      select [⟨0, 5⟩, ⟨5, 10⟩, ⟨20, 30⟩]
        [⟨0, false⟩, ⟨5, true⟩, ⟨5, false⟩, ⟨10, true⟩, ⟨20, false⟩, ⟨30, true⟩] = none := by
  decide

end BoundedClock.Select
