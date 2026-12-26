import BoundedClock.Bracket
import BoundedClock.Floor
import BoundedClock.Leap
import BoundedClock.Meet

/-!
# Across a leap second

`Leaps::judge` in `wall.rs` and `spanned` in `ntp/leap.rs`, and what they give
at a UTC leap second.

A1's UTC is modelled from `unleapt`, the time that would be had there been no
leap: it never goes back. Actual time is `unleapt` until that reaches the
leap, at the month's end for an inserted second and a second before it for a
deleted one, and a second less or more from then on. A sample's timescale is
the one its sync's replies were stamped on: `unleapt` before the leap, actual
time after it.
-/

namespace BoundedClock.Across

open Leap Guarantees

/-! ## The model of `judge` -/

/-- `LeapSecond`. -/
structure Second where
  monthEnd : Nat
  kinds : Kinds
  deriving DecidableEq

def Second.lastSecond (s : Second) : Nat := s.monthEnd - second

/-- `LeapSecond::joined`. -/
def Second.joined (s pending : Second) : Second :=
  if s.monthEnd = pending.monthEnd then
    { s with kinds := if s.kinds = pending.kinds then s.kinds else .either }
  else s

structure Leaps where
  pending : Option Second
  passed : Option Nat
  deriving DecidableEq

/-- `Leaps::may_be_past`. -/
def Leaps.mayBePast (l : Leaps) (latest : Nat) : Prop :=
  ∃ p, l.pending = some p ∧ p.lastSecond ≤ latest

instance (l : Leaps) (latest : Nat) : Decidable (l.mayBePast latest) :=
  match h : l.pending with
  | none => isFalse fun ⟨_, hp, _⟩ => by simp [h] at hp
  | some p =>
    if past : p.lastSecond ≤ latest then isTrue ⟨p, h, past⟩
    else isFalse fun ⟨q, hq, hl⟩ => past (by rw [h] at hq; cases hq; exact hl)

/-- The pending leap the sync clears: the one actual time had certainly
passed when the sync began. -/
def cleared (l : Leaps) (begun : Nat) : Option Second :=
  l.pending.filter fun s => s.monthEnd ≤ begun

def joinedWith : Option Second → Option Second → Option Second
  | some a, some p => some (a.joined p)
  | a, p => a.or p

def next (l : Leaps) (announced : Option Second) (begun : Nat) : Leaps :=
  let c := cleared l begun
  let passed := (c.map (·.monthEnd)).or l.passed
  ⟨(joinedWith announced (l.pending.filter fun _ => c.isNone)).filter
      fun s => passed != some s.monthEnd, passed⟩

/-- `Leaps::judge`, over `begun` and `ended`, the ends of `spanned`: the leaps
kept and the one cleared, or an error with the leaps to keep as the sync takes
no sample. -/
def judge (l : Leaps) (announced : Option Second) (begun ended : Nat) :
    Except Leaps (Leaps × Option Second) :=
  if cleared l begun = none ∧ (next l announced begun).mayBePast ended then
    .error (next l announced begun)
  else .ok (next l announced begun, cleared l begun)

theorem judge_ok {l l' : Leaps} {announced c : Option Second} {begun ended : Nat}
    (h : judge l announced begun ended = .ok (l', c)) :
    l' = next l announced begun ∧ c = cleared l begun ∧
      (c = none → ¬l'.mayBePast ended) := by
  unfold judge at h
  split at h
  · cases h
  · rename_i taken
    cases h
    exact ⟨rfl, rfl, fun none may => taken ⟨none, may⟩⟩

/-- Only a sync begun past a leap clears it. -/
theorem cleared_passed {l : Leaps} {begun : Nat} {s : Second}
    (h : cleared l begun = some s) : s.monthEnd ≤ begun := by
  unfold cleared at h
  simpa using (Option.filter_eq_some_iff.mp h).2

/-- A pending leap stays pending until a sync clears it, whether or not that
sync is taken. -/
theorem stays_pending {l : Leaps} {announced : Option Second} {begun : Nat} {p : Second}
    (pending : l.pending = some p) (fresh : l.passed ≠ some p.monthEnd)
    (kept : cleared l begun = none)
    (month : ∀ a, announced = some a → a.monthEnd = p.monthEnd) :
    ∃ q, (next l announced begun).pending = some q ∧ q.monthEnd = p.monthEnd := by
  have keeps : l.pending.filter (fun _ => (cleared l begun).isNone) = some p := by
    simp [pending, kept]
  have passed : ((cleared l begun).map (·.monthEnd)).or l.passed = l.passed := by
    simp [kept]
  obtain ⟨q, hq, same⟩ : ∃ q, joinedWith announced (some p) = some q ∧ q.monthEnd = p.monthEnd := by
    cases announced with
    | none => exact ⟨p, rfl, rfl⟩
    | some a =>
      refine ⟨a.joined p, rfl, ?_⟩
      have := month a rfl
      unfold Second.joined
      split <;> exact this
  refine ⟨q, ?_, same⟩
  simp only [next, keeps, passed, hq, Option.filter_some]
  rw [ite_eq_left (by rw [same]; simpa using fresh)]

/-! ## The ends of a sync -/

/-- `median` of ends already sorted. -/
def median (sorted : List Nat) : Nat := sorted[(sorted.length - 1) / 2]?.getD 0

/-- When most of the marked ends are honest, the median is no further out than
some honest one, either way. -/
theorem median_within {s : List (Nat × Bool)} (sorted : s.Pairwise fun a b => a.1 ≤ b.1)
    (majority : s.length < 2 * s.countP (·.2)) :
    (∃ x ∈ s, x.2 = true ∧ median (s.map (·.1)) ≤ x.1) ∧
      (∃ y ∈ s, y.2 = true ∧ y.1 ≤ median (s.map (·.1))) := by
  have le : s.countP (·.2) ≤ s.length := List.countP_le_length
  have hk : (s.length - 1) / 2 < s.length := by omega
  have value : median (s.map (·.1)) = s[(s.length - 1) / 2].1 := by
    simp [median, hk]
  rw [value]
  generalize hk' : (s.length - 1) / 2 = k at hk ⊢
  have honest : ∀ part : List (Nat × Bool), 0 < part.countP (·.2) → ∃ x ∈ part, x.2 = true :=
    fun part h => List.countP_pos_iff.mp h
  constructor
  · have split := List.countP_append (p := fun x : Nat × Bool => x.2) (l₁ := s.take k)
      (l₂ := s.drop k)
    rw [List.take_append_drop] at split
    have few : (s.take k).countP (·.2) ≤ k :=
      Nat.le_trans List.countP_le_length (by simp; omega)
    obtain ⟨x, mem, hx⟩ := honest (s.drop k) (by omega)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
    simp only [List.getElem_drop] at hx ⊢
    simp only [List.length_drop] at hi
    refine ⟨_, List.getElem_mem (show k + i < s.length by omega), hx, ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | pos
    · exact Nat.le_refl _
    · exact List.pairwise_iff_getElem.mp sorted k (k + i) hk (by omega) (by omega)
  · have split := List.countP_append (p := fun x : Nat × Bool => x.2) (l₁ := s.take (k + 1))
      (l₂ := s.drop (k + 1))
    rw [List.take_append_drop] at split
    have few : (s.drop (k + 1)).countP (·.2) ≤ s.length - (k + 1) :=
      Nat.le_trans List.countP_le_length (by simp)
    obtain ⟨y, mem, hy⟩ := honest (s.take (k + 1)) (by omega)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
    simp only [List.getElem_take] at hy ⊢
    simp only [List.length_take] at hi
    refine ⟨_, List.getElem_mem (show i < s.length by omega), hy, ?_⟩
    rcases Nat.lt_or_ge i k with lt | ge
    · exact List.pairwise_iff_getElem.mp sorted i k (by omega) hk lt
    · have : i = k := by omega
      subst this
      exact Nat.le_refl _

/-- `spanned`'s lower end: the median of the send-time lower ends, less the
unslewed time the sync took, `since`, and a second. -/
def spannedBegun (lows : List Nat) (since : Nat) : Nat := median lows - since - second

/-! ## A1 at a leap -/

/-- The `unleapt` time at which a leap of the month ending at `monthEnd`
moves actual time. A deleted second is the month's last, an inserted one
repeats it. -/
def leapsAt (deleted : Bool) (monthEnd : Nat) : Nat :=
  if deleted then monthEnd - second else monthEnd

/-- Actual time, on UTC with a leap at the end of the month. -/
def actual (deleted : Bool) (monthEnd : Nat) (unleapt : Nat → Nat) (i : Nat) : Nat :=
  if unleapt i < leapsAt deleted monthEnd then unleapt i
  else if deleted then unleapt i + second else unleapt i - second

/-- Actual time never goes back further than the start of the month's last
second. -/
def Back (τ : Nat → Nat) (n : Nat) : Prop := ∀ a b, a ≤ b → min (τ a) n ≤ τ b

theorem actual_back {deleted : Bool} {monthEnd : Nat} {unleapt : Nat → Nat}
    (steady : Steady unleapt) : Back (actual deleted monthEnd unleapt) (monthEnd - second) := by
  intro a b hab
  have := steady a b hab
  unfold actual leapsAt
  cases deleted <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> split <;> omega

/-- From the leap on, actual time never goes back. -/
theorem actual_steady_after {deleted : Bool} {monthEnd : Nat} {unleapt : Nat → Nat}
    (steady : Steady unleapt) {p : Nat} (after : leapsAt deleted monthEnd ≤ unleapt p) :
    ∀ a b, p ≤ a → a ≤ b → actual deleted monthEnd unleapt a ≤ actual deleted monthEnd unleapt b := by
  intro a b ha hab
  have := steady a b hab
  have := steady p a ha
  have na : ¬unleapt a < leapsAt deleted monthEnd := by omega
  have nb : ¬unleapt b < leapsAt deleted monthEnd := by omega
  simp only [actual, na, nb, ↓reduceIte]
  cases deleted <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-! ## Which side of the leap a sample is on -/

/-- A leap is cleared only by a sync begun after it: from the first request on,
every instant is past the leap and actual time past the month's end. So every
request of the sync was sent after it, and its sample is on actual time's
timescale.

`q` is an honest exchange, sent at `sent`, that the median is no further out
than (`median_within`): its range's lower end at send, `low`, is past actual
time by no more than `missed`, the pause a short T4 hides (`Ntp`), and no
request was sent before `start`, from which the unslewed clock counted
`since`, short of `unleapt` time by no more than `slack`. -/
theorem cleared_after_the_leap {deleted : Bool} {monthEnd : Nat} {unleapt : Nat → Nat}
    {l : Leaps} {s : Second} {lows : List Nat} {since low missed slack start sent : Nat}
    (steady : Steady unleapt)
    (judged : cleared l (spannedBegun lows since) = some s) (month : s.monthEnd = monthEnd)
    (real : second ≤ monthEnd) (honest : median lows ≤ low)
    (held : low ≤ actual deleted monthEnd unleapt sent + missed) (order : start ≤ sent)
    (counted : unleapt sent ≤ unleapt start + since + slack) (small : slack + missed ≤ second) :
    ∀ i, start ≤ i →
      leapsAt deleted monthEnd ≤ unleapt i ∧ monthEnd ≤ actual deleted monthEnd unleapt i := by
  intro i hi
  have past := cleared_passed judged
  rw [month] at past
  unfold spannedBegun at past
  have first := steady start i hi
  have := steady start sent order
  unfold actual leapsAt at *
  have : second = 1000000000 := rfl
  cases deleted <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> split at held <;>
    refine ⟨by omega, ?_⟩ <;> split <;> omega

/-- A sync taken while the leap stays pending stored its sample before the
leap: no reply in it can be from after, and every sample in the window is on
`unleapt`'s timescale.

`q` is an honest answer the median is no further out than: its range's upper
end at `stored` is at or past `unleapt` or actual time then, whichever side of
the leap it was stamped. -/
theorem taken_before_the_leap {deleted : Bool} {monthEnd : Nat} {unleapt : Nat → Nat}
    {l l' : Leaps} {announced : Option Second} {p : Second} {begun ended high stored : Nat}
    (judged : judge l announced begun ended = .ok (l', none)) (pending : l'.pending = some p)
    (month : p.monthEnd = monthEnd) (honest : high ≤ ended)
    (held : unleapt stored ≤ high ∨ actual deleted monthEnd unleapt stored ≤ high) :
    unleapt stored < leapsAt deleted monthEnd := by
  have short := (judge_ok judged).2.2 rfl
  have : ended < monthEnd - second :=
    Nat.lt_of_not_le fun le => short ⟨p, pending, by unfold Second.lastSecond; omega⟩
  refine Nat.lt_of_not_le fun after => ?_
  unfold actual leapsAt at *
  have : second = 1000000000 := rfl
  cases deleted <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;>
    rcases held with h | h <;> (try split at h) <;> omega

/-! ## Readings -/

/-- A reading short of the month's last second, from samples on `unleapt`'s
timescale, was taken before the leap, so it holds actual time. -/
theorem short_of_the_last_second {deleted : Bool} {monthEnd : Nat} {unleapt : Nat → Nat}
    {r : Span} {i : Nat} (held : r.Brackets (unleapt i)) (short : r.latest < monthEnd - second) :
    unleapt i < leapsAt deleted monthEnd ∧ r.Brackets (actual deleted monthEnd unleapt i) := by
  unfold Span.Brackets at held
  have before : unleapt i < leapsAt deleted monthEnd := by
    unfold leapsAt
    cases deleted <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  refine ⟨before, ?_⟩
  unfold Span.Brackets actual
  rw [ite_eq_left before]
  exact held

/-- `Sampled::now` returns no reading `past` rejects. -/
theorem now_not_past {older : List Taken.Taken} {newest : Taken.Taken} {m : Taken.Moment}
    {past : Nat → Bool} {r : Span} (h : Now.now older newest m past = some r) :
    past r.latest = false := by
  simp only [Now.now, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · cases h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, h⟩ := h
  split at h
  · cases h
  · rename_i short
    cases h
    simpa using short

section
open Sample Drift Taken Measured Meet Now Select Vote Bracket

/-- G1 and G2 across a leap, end to end: with the leap pending, every reading
`Sampled::now` returns is short of the month's last second and brackets actual
time, whatever the instant. The hypotheses are `Bracket.bracketed`'s, on
`unleapt`'s timescale, which `taken_before_the_leap` puts the window on. -/
theorem bracketed_across {older : List Taken} {newest : Taken} {m : Taken.Moment}
    {deleted : Bool} {monthEnd : Nat} {q num den τ₁ : Int} {τ : Taken → Int}
    {unleapt : Nat → Nat} {c : Call} (hq : 0 < q) (hd : 0 < den)
    (held : ∀ s ∈ window older newest, Held q s (τ s))
    (steady : Measured.Steady q τ num den (window older newest))
    (synced : ∀ t ∈ window older newest, ∃ τ₀, Synced t τ₀ ∧
      Nonempty (Read (of (window older newest)) num den t m τ₀ τ₁))
    (nanos : 0 ≤ τ₁ ∧ τ₁ ≤ u64Max) (valid : m.Valid)
    (during : ∃ i, c.inv ≤ i ∧ i ≤ c.ret ∧ unleapt i = τ₁.toNat)
    (call : now older newest m (fun latest => decide (monthEnd - second ≤ latest)) =
      some c.reading) :
    WellFormed c ∧ Guarantees.Bracketed (actual deleted monthEnd unleapt) c ∧
      c.reading.latest < monthEnd - second := by
  have short : c.reading.latest < monthEnd - second := by
    have := now_not_past call
    simp only [decide_eq_false_iff_not] at this
    omega
  obtain ⟨wf, t, inv, ret, holds⟩ :=
    Bracket.bracketed hq hd held steady synced nanos valid during call
  exact ⟨wf, ⟨t, inv, ret, (short_of_the_last_second holds short).2⟩, short⟩

end

/-- `take` restarts the window after a leap that happened: its ranges, on
`unleapt`'s timescale and moved by the step, meet the fresh one on actual
time's, so `moved` holds. -/
theorem moved_after_the_leap {earlier : List (Int × Int)} {ours : Int × Int} {t step : Int}
    (held : ∀ p ∈ earlier, Meet.Holds t p) (fresh : Meet.Holds (t + step) ours) :
    Meet.meet (earlier.map (fun p => (p.1 + step, p.2 + step)) ++ [ours]) ≠ none := by
  obtain ⟨m, hm, _⟩ := Meet.meet_brackets
    (ps := earlier.map (fun p => (p.1 + step, p.2 + step)) ++ [ours]) (t := t + step)
    (by simp) fun q hq => by
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        have := held p hp
        unfold Meet.Holds at *
        dsimp only
        omega
      · rw [List.mem_singleton] at hq
        exact hq ▸ fresh
  rw [hm]
  exact Option.some_ne_none m

/-! ## The guarantees across the leap

A raw reading, taken at `p`, is from one side of the leap or the other: short
of the month's last second (`before_the_leap`), or from an instant after which
actual time stays past the month's end (`after_the_leap`). Either way actual
time never again falls below its `earliest`, and until `p` had never passed its
`latest`, so the floor serves readings that keep `Stays` and `Unreached`, and
`Guarantees` and `Floor` give G3, G4, G9, G10 and G11 from those. -/

def Sided (deleted : Bool) (monthEnd : Nat) (unleapt : Nat → Nat) (e : Floor.Read) : Prop :=
  e.1.Brackets (actual deleted monthEnd unleapt e.2) ∧
    (e.1.latest < monthEnd - second ∨
      leapsAt deleted monthEnd ≤ unleapt e.2 ∧
        ∀ i, e.2 ≤ i → monthEnd ≤ actual deleted monthEnd unleapt i)

section
open Sample Drift Taken Measured Meet Now Select Vote Bracket

/-- A reading `Sampled::now` returns with the leap pending, from
`bracketed_across`'s hypotheses. -/
theorem before_the_leap {older : List Taken} {newest : Taken} {m : Taken.Moment}
    {deleted : Bool} {monthEnd p : Nat} {q num den τ₁ : Int} {τ : Taken → Int}
    {unleapt : Nat → Nat} {r : Span} (hq : 0 < q) (hd : 0 < den)
    (held : ∀ s ∈ window older newest, Held q s (τ s))
    (steady : Measured.Steady q τ num den (window older newest))
    (synced : ∀ t ∈ window older newest, ∃ τ₀, Synced t τ₀ ∧
      Nonempty (Read (of (window older newest)) num den t m τ₀ τ₁))
    (nanos : 0 ≤ τ₁ ∧ τ₁ ≤ u64Max) (valid : m.Valid) (taken : unleapt p = τ₁.toNat)
    (call : now older newest m (fun latest => decide (monthEnd - second ≤ latest)) = some r) :
    Sided deleted monthEnd unleapt (r, p) := by
  obtain ⟨_, ⟨t, inv, ret, holds⟩, short⟩ :=
    bracketed_across (c := ⟨p, p, r⟩) (deleted := deleted) hq hd held steady synced nanos valid
      ⟨p, Nat.le_refl _, Nat.le_refl _, taken⟩ call
  have : t = p := by
    dsimp only at inv ret
    omega
  exact ⟨this ▸ holds, .inl short⟩

end

/-- A reading that brackets actual time, as `Bracket.bracketed` gives for a
window `take` restarted (`moved_after_the_leap`), taken after the first request
of a sync that cleared the leap. -/
theorem after_the_leap {deleted : Bool} {monthEnd p : Nat} {unleapt : Nat → Nat}
    {l : Leaps} {s : Second} {lows : List Nat} {since low missed slack start sent : Nat}
    {r : Span} (steady : Steady unleapt)
    (judged : cleared l (spannedBegun lows since) = some s) (month : s.monthEnd = monthEnd)
    (real : second ≤ monthEnd) (honest : median lows ≤ low)
    (held : low ≤ actual deleted monthEnd unleapt sent + missed) (order : start ≤ sent)
    (counted : unleapt sent ≤ unleapt start + since + slack) (small : slack + missed ≤ second)
    (taken : start ≤ p) (brackets : r.Brackets (actual deleted monthEnd unleapt p)) :
    Sided deleted monthEnd unleapt (r, p) := by
  have past := cleared_after_the_leap steady judged month real honest held order counted small
  exact ⟨brackets, .inr ⟨(past p taken).1, fun i hi => (past i (by omega)).2⟩⟩

theorem Sided.stays {deleted : Bool} {monthEnd : Nat} {unleapt : Nat → Nat} {e : Floor.Read}
    (steady : Steady unleapt) (h : Sided deleted monthEnd unleapt e) :
    ∀ q, e.2 ≤ q → e.1.earliest ≤ actual deleted monthEnd unleapt q := by
  obtain ⟨held, side⟩ := h
  intro q hq
  unfold Span.Brackets at held
  rcases side with short | ⟨after, _⟩
  · have := actual_back (deleted := deleted) (monthEnd := monthEnd) steady e.2 q hq
    omega
  · have := actual_steady_after steady after e.2 q (Nat.le_refl _) hq
    omega

theorem Sided.unreached {deleted : Bool} {monthEnd : Nat} {unleapt : Nat → Nat} {e : Floor.Read}
    (steady : Steady unleapt) (h : Sided deleted monthEnd unleapt e) :
    ∀ q, q ≤ e.2 → actual deleted monthEnd unleapt q ≤ e.1.latest := by
  obtain ⟨held, side⟩ := h
  intro q hq
  have := steady q e.2 hq
  unfold Span.Brackets at held
  unfold actual leapsAt at *
  have : second = 1000000000 := rfl
  rcases side with short | ⟨after, past⟩
  · cases deleted <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;>
      split <;> split at held <;> omega
  · have now := past e.2 (Nat.le_refl _)
    cases deleted <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;>
      split <;> split at held <;> split at now <;> omega

theorem honest_of_sided {deleted : Bool} {monthEnd : Nat} {unleapt : Nat → Nat}
    {es : List Floor.Read} (steady : Steady unleapt)
    (sorted : es.Pairwise fun a b => a.2 ≤ b.2) (sided : ∀ e ∈ es, Sided deleted monthEnd unleapt e)
    {last : Nat} (first : ∀ e ∈ es, last ≤ e.2) :
    Floor.Honest (actual deleted monthEnd unleapt) last es := by
  induction es generalizing last with
  | nil => exact trivial
  | cons e rest ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sorted
    have here := sided e List.mem_cons_self
    exact ⟨here.1, first e List.mem_cons_self, here.stays steady,
      ih tail (fun x hx => sided x (List.mem_cons_of_mem _ hx)) head⟩

/-- What every reading a clock serves across the leap keeps, whatever its floor
raised. -/
theorem served_across {deleted : Bool} {monthEnd : Nat} {unleapt : Nat → Nat}
    {es : List Floor.Read} (steady : Steady unleapt)
    (sorted : es.Pairwise fun a b => a.2 ≤ b.2) (sided : ∀ e ∈ es, Sided deleted monthEnd unleapt e)
    {c : Call} (h : Floor.served es c) :
    Stays (actual deleted monthEnd unleapt) c ∧ Unreached (actual deleted monthEnd unleapt) c := by
  have honest := honest_of_sided steady sorted sided (fun _ _ => Nat.zero_le _)
  refine ⟨(Floor.honest_served honest h).2, ?_⟩
  obtain ⟨i, raw, p, hi, inv, ret, h⟩ := h
  have here := sided _ (List.mem_of_getElem? hi)
  have latest : c.reading.latest = raw.latest := by rw [(Floor.peek_ok (Floor.hold_ok h).1).2]
  obtain ⟨il, ie⟩ := List.getElem?_eq_some_iff.mp hi
  have split : es = es.take i ++ (raw, p) :: es.drop (i + 1) := by
    rw [← ie, List.getElem_cons_drop, List.take_append_drop]
  rw [split] at honest
  obtain ⟨r, hr, hb, _⟩ :=
    Floor.honest_reads (f := Floor.start) (fun _ _ => Nat.zero_le _) rfl honest
  rw [h] at hr
  cases hr
  exact ⟨p, inv, ret, hb, fun q hq => latest ▸ here.unreached steady q hq⟩

/-- G11 across the leap, on any two clocks, through their floors. -/
theorem commit_wait_across {deleted : Bool} {monthEnd : Nat} {unleapt : Nat → Nat}
    {es₁ es₂ : List Floor.Read} {w : Guarantees.Wait} {c : Call} (steady : Steady unleapt)
    (sorted₁ : es₁.Pairwise fun a b => a.2 ≤ b.2)
    (sided₁ : ∀ e ∈ es₁, Sided deleted monthEnd unleapt e)
    (sorted₂ : es₂.Pairwise fun a b => a.2 ≤ b.2)
    (sided₂ : ∀ e ∈ es₂, Sided deleted monthEnd unleapt e)
    (hw : (Floor.clockOf es₁).waits w) (hc : (Floor.clockOf es₂).calls c) (after : w.res ≤ c.inv) :
    w.moment < c.reading.latest :=
  Floor.honest_commit_wait (honest_of_sided steady sorted₁ sided₁ fun _ _ => Nat.zero_le _)
    (honest_of_sided steady sorted₂ sided₂ fun _ _ => Nat.zero_le _) hw hc after

/-! ## A real leap

The second inserted at the end of 2016: `i` counts nanoseconds from ten
seconds before it. -/

def end2016 : Nat := 1483228800 * second

def unleapt2016 (i : Nat) : Nat := end2016 - 10 * second + i

theorem steady2016 : Steady unleapt2016 := fun a b h => by unfold unleapt2016; omega

/- The repeated second: at 10.5 s, actual time reads 0.5 s before the month's
end again. -/
example : actual false end2016 unleapt2016 (10 * second + second / 2) =
    end2016 - second / 2 := by decide

/- A sync begun 12 s in, a second past the repeated one, clears the leap; its
honest reply is on actual time. -/
example : cleared ⟨some ⟨end2016, .inserted⟩, none⟩
    (spannedBegun [actual false end2016 unleapt2016 (12 * second)] 0) =
    some ⟨end2016, .inserted⟩ := by decide

/- One begun 100 ms before the leap, stored a second later, is refused. -/
example : judge ⟨some ⟨end2016, .inserted⟩, none⟩ none (end2016 - 2 * second)
    (end2016 + second) = .error ⟨some ⟨end2016, .inserted⟩, none⟩ := rfl

/- A clock whose floor serves readings short of the last second keeps its
`earliest` behind actual time through the repeated second. -/
example (es : List Floor.Read) (sorted : es.Pairwise fun a b => a.2 ≤ b.2)
    (sided : ∀ e ∈ es, Sided false end2016 unleapt2016 e) (c₁ c₂ : Call)
    (h₁ : Floor.served es c₁) (h₂ : Floor.served es c₂) (apart : c₁.ret ≤ c₂.inv) :
    c₁.reading.earliest ≤ c₂.reading.latest :=
  consistent (served_across steady2016 sorted sided h₁).1
    (served_across steady2016 sorted sided h₂).1.bracketed apart

end BoundedClock.Across
