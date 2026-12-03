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

/-- `reached`: the first edge at which `count` edges of the opening kind,
less the others, reaches `maj`. -/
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

/-! ## Tallies -/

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

/-! ## The sweep -/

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

/-! ## Cutting the sorted edges at a point -/

/-- The edges at or before a low edge at `p`. -/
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

theorem coverage_take {rs : List Range} {es : List Edge} (wf : ∀ r ∈ rs, r.WellFormed)
    (sorted : es.Pairwise Edge.Le) (perm : es.Perm (edges rs)) (p : Int) :
    tally false (es.take (es.filter (before p)).length) = coverage rs p := by
  rw [← filter_take sorted, tally_perm false (perm.filter _), tally_before p wf]

/-! ## The low end -/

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
  · have hcov := coverage_take wf sorted perm v
    rw [← filter_take sorted] at hcov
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

/-! ## The high end, as the low end of the mirrored ranges -/

def Edge.mirror (e : Edge) : Edge := ⟨-e.pos, !e.high⟩

def Range.mirror (r : Range) : Range := ⟨-r.hi, -r.lo⟩

theorem reached_mirror {maj : Nat} :
    ∀ (es : List Edge) (count : Int),
      reached true maj es count = (reached false maj (es.map Edge.mirror) count).map (- ·)
  | [], _ => rfl
  | e :: es, count => by
    have hw : weight false e.mirror = weight true e := by
      cases h : e.high <;> simp [weight, Edge.mirror, h]
    simp only [reached, List.map_cons, hw]
    split
    · simp [Edge.mirror]
    · exact reached_mirror es _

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

theorem high_spec {rs : List Range} {es : List Edge} (wf : ∀ r ∈ rs, r.WellFormed)
    (sorted : es.Pairwise Edge.Le) (perm : es.Perm (edges rs)) :
    (reached true (majority rs) es.reverse 0 = none → ∀ p, coverage rs p < majority rs) ∧
    ∀ v, reached true (majority rs) es.reverse 0 = some v →
      majority rs ≤ coverage rs v ∧ ∀ p, majority rs ≤ coverage rs p → p ≤ v := by
  have wf' : ∀ r ∈ rs.map Range.mirror, r.WellFormed := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    have := wf x hx
    unfold Range.WellFormed Range.mirror at *
    simp only
    omega
  have sorted' : (es.reverse.map Edge.mirror).Pairwise Edge.Le := by
    rw [List.pairwise_map, List.pairwise_reverse]
    refine sorted.imp fun {a b} h => ?_
    unfold Edge.Le Edge.mirror at *
    cases ha : a.high <;> cases hb : b.high <;> simp_all <;> omega
  have perm' : (es.reverse.map Edge.mirror).Perm (edges (rs.map Range.mirror)) :=
    ((List.reverse_perm es).trans perm).map _ |>.trans (edges_mirror rs)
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

/-! ## What `select` gives -/

/-- The interval runs from the lowest to the highest point a majority of
ranges cover. -/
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

/-- `Disagree` only when no point is covered by a majority (A2's detectable part). -/
theorem select_none {rs : List Range} {es : List Edge}
    (wf : ∀ r ∈ rs, r.WellFormed) (sorted : es.Pairwise Edge.Le) (perm : es.Perm (edges rs))
    (h : select rs es = none) (p : Int) : coverage rs p < majority rs := by
  simp only [select, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_none_iff] at h
  cases hl : reached false (majority rs) es 0 with
  | none => exact low_none wf sorted perm hl p
  | some l =>
    have hk := h l hl
    cases hk' : reached true (majority rs) es.reverse 0 with
    | none =>
      have := (high_spec wf sorted perm).1 hk' l
      have := (low_some wf sorted perm hl).1
      omega
    | some k => simp [hk'] at hk

/-- A2: at most `(n − 1) / 2` of the `n` answers are false, the most a
majority outvotes, so the honest ranges, which hold the actual offset `θ`,
are a majority. -/
def Honest (rs : List Range) (honest : Range → Bool) (θ : Int) : Prop :=
  0 < rs.length ∧ rs.length - (rs.length - 1) / 2 ≤ rs.countP honest ∧
    ∀ r ∈ rs, honest r = true → r.Covers θ = true

theorem honest_majority {rs : List Range} {honest : Range → Bool} {θ : Int}
    (h : Honest rs honest θ) : majority rs ≤ coverage rs θ := by
  obtain ⟨n, count, holds⟩ := h
  have : rs.countP honest ≤ coverage rs θ := List.countP_mono_left fun r hr hh => holds r hr hh
  unfold majority
  omega

/-- G2.1: the interval holds the actual offset. -/
theorem select_contains {rs : List Range} {es : List Edge} {honest : Range → Bool} {θ : Int}
    (wf : ∀ r ∈ rs, r.WellFormed) (sorted : es.Pairwise Edge.Le) (perm : es.Perm (edges rs))
    (h : Honest rs honest θ) : ∃ lo hi, select rs es = some (lo, hi) ∧ lo ≤ θ ∧ θ ≤ hi := by
  have hθ := honest_majority h
  cases hs : select rs es with
  | none => have := select_none wf sorted perm hs θ; omega
  | some i =>
    obtain ⟨lo, hi⟩ := i
    exact ⟨lo, hi, rfl, (select_some wf sorted perm hs).2.2 θ hθ⟩

/-! ## Falsetickers -/

theorem foldl_max :
    ∀ (l : List Int) (a : Int),
      a ≤ l.foldl max a ∧ (∀ x ∈ l, x ≤ l.foldl max a) ∧ (l.foldl max a = a ∨ l.foldl max a ∈ l)
  | [], a => by simp
  | x :: xs, a => by
    obtain ⟨ha, hall, hin⟩ := foldl_max xs (max a x)
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨by omega, ⟨by omega, hall⟩, ?_⟩
    rcases hin with h | h
    · rw [h]; omega
    · exact Or.inr (Or.inr h)

/-- A range holds a point a majority covers exactly when `holds_a_majority_point`
says so: the code checks only the range's low end and the low ends inside it. -/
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
    obtain ⟨hm, hall, hin⟩ := foldl_max lows r.lo
    generalize lows.foldl max r.lo = m at hm hall hin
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

/-- G2.1: no honest server is named a falseticker. -/
theorem honest_not_falseticker {rs : List Range} {honest : Range → Bool} {θ : Int} {r : Range}
    (h : Honest rs honest θ) (hr : r ∈ rs) (hh : honest r = true) :
    holdsAMajorityPoint rs r = true := by
  have cov := h.2.2 r hr hh
  simp only [Range.Covers, Bool.and_eq_true, decide_eq_true_eq] at cov
  exact (holds_iff (by unfold Range.WellFormed; omega)).mpr
    ⟨θ, cov.1, cov.2, honest_majority h⟩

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
