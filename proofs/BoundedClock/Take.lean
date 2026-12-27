import BoundedClock.Across
import BoundedClock.Floor

/-!
# The window a sync stores

`Sampled::taking` and `Sampled::take` in `wall.rs`, written by hand, and what a
clock does under its lock: syncs, which move the window, and readings, which
read it. `raws` is the raw readings such a history hands the floor.

A sync is what `agree` gives: the sample and the moment it was taken, the ends
of `spanned`, and the leap it noted. One that fails before `take` leaves the
window as it was, so it isn't in a history. `agree` is modelled as far as the
sample and its moment.
-/

namespace BoundedClock.Take

open Leap Across Sample Drift Taken Measured Meet Now Select Vote

structure Window where
  older : List Taken
  newest : Taken
  leaps : Leaps

def Window.samples (w : Window) : List Taken := window w.older w.newest

/-- `Window`'s cached `drift`, which `Window::of` takes from its samples. -/
def Window.drift (w : Window) : Drifting := of w.samples

/-- `Window::read`. -/
def Window.read (w : Window) (m : Moment) : Option Span :=
  now w.older w.newest m fun latest => decide (w.leaps.mayBePast latest)

structure Synced where
  taken : Taken
  begun : Nat
  ended : Nat
  announced : Option Second

/-- `agree` in `ntp/mod.rs`: `answers` are the replies that answered, each
aged to the moment `m`, or `none` where aging it faulted, which fails the
sync. -/
def agree {α : Type} (heed : List α → List α) (answers : List (Option (Sample × Option α)))
    (es : List Edge) (m : Moment) : Option Taken :=
  if answers.all (·.isSome) then
    match vote heed (answers.filterMap id) es with
    | .ok v => some ⟨v.sample, m⟩
    | .error _ => none
  else none

/-- A2 as far as the clock can see it: enough answers, and a point that more
than half their ranges cover. -/
def Quorum {α : Type} (answers : List (Sample × Option α)) : Prop :=
  minAnswers ≤ answers.length ∧
    ∃ p, majority (ranges answers) ≤ coverage (ranges answers) p

/-- G14's sync: one `agree` gives was voted by a quorum. `valid` is the Rust
types of a sample, and `sorted` and `perm` the sort `select` does. -/
theorem agree_quorum {α : Type} {heed : List α → List α}
    {answers : List (Option (Sample × Option α))} {es : List Edge} {m : Moment} {t : Taken}
    (valid : ∀ a ∈ answers.filterMap id, a.1.Valid) (sorted : es.Pairwise Edge.Le)
    (perm : es.Perm (edges (ranges (answers.filterMap id))))
    (h : agree heed answers es m = some t) : Quorum (answers.filterMap id) := by
  unfold agree at h
  split at h
  · split at h
    · rename_i v voted
      refine ⟨Nat.le_of_not_lt fun few => ?_, ?_⟩
      · rw [vote_too_few few] at voted
        cases voted
      · obtain ⟨lo, hi, selected, _⟩ := vote_ok voted
        exact ⟨lo, (select_some (ranges_wellFormed valid) sorted perm selected).1⟩
    · cases h
  · cases h

/-- E11, E12: with no answer, or one or two, the sync fails. -/
theorem agree_too_few {α : Type} {heed : List α → List α}
    {answers : List (Option (Sample × Option α))} {es : List Edge} {m : Moment}
    (few : (answers.filterMap id).length < minAnswers) : agree heed answers es m = none := by
  unfold agree
  rw [vote_too_few few]
  split <;> rfl

/-- What `take` returns. -/
inductive Stored where
  | ok
  | unsynchronized
  | drifted
  /-- `fresh.range(fresh.at, drift)?`: the stored moment holds a suspend. -/
  | faulted
  deriving DecidableEq

def nanosPerSecond : Int := 1000000000

/-- `LeapSecond::unix_steps`. -/
def unixSteps (k : Kinds) : List Int :=
  (if k ≠ .deleted then [-nanosPerSecond] else []) ++
    (if k ≠ .inserted then [nanosPerSecond] else [])

def shifted (step : Int) (p : Int × Int) : Int × Int := (p.1 + step, p.2 + step)

def agrees (earlier : List (Int × Int)) (ours : Int × Int) (step : Int) : Bool :=
  (meet (earlier.map (shifted step) ++ [ours])).isSome

def windowLen : Nat := 8

/-- The samples that don't fault at the fresh one's moment. -/
def Window.compared (w : Window) (m : Moment) : List Taken :=
  w.samples.filter fun t => (range t m w.drift).isSome

def Window.earlier (w : Window) (m : Moment) : List (Int × Int) :=
  w.samples.filterMap (range · m w.drift)

def Window.asIs (w : Window) (fresh : Taken) (ours : Int × Int) : Bool :=
  agrees (w.earlier fresh.moment) ours 0

def Window.moved (w : Window) (fresh : Taken) (ours : Int × Int) (cleared : Option Second) : Bool :=
  cleared.any fun c => (unixSteps c.kinds).any (agrees (w.earlier fresh.moment) ours)

/-- The window with the fresh sample appended, the oldest dropped from a full
one. -/
def Window.appended (w : Window) (fresh : Taken) (leaps : Leaps) : Window :=
  let samples := w.compared fresh.moment
  ⟨if samples.length = windowLen then samples.drop 1 else samples, fresh, leaps⟩

/-- The window `take` stores. -/
def Window.next (w : Window) (fresh : Taken) (leaps : Leaps) (asIs moved : Bool) : Window :=
  if moved || !asIs && !breaksLimit (w.appended fresh leaps).samples then ⟨[], fresh, leaps⟩
  else w.appended fresh leaps

/-- `Sampled::take`. -/
def take (w : Window) (s : Synced) : Window × Stored :=
  match judge w.leaps s.announced s.begun s.ended with
  | .error kept => ({ w with leaps := kept }, .unsynchronized)
  | .ok (leaps, cleared) =>
    match range s.taken s.taken.moment w.drift with
    | none => (w, .faulted)
    | some ours =>
      let asIs := w.asIs s.taken ours
      let moved := w.moved s.taken ours cleared
      let next := w.next s.taken leaps asIs moved
      (next, if !(asIs || moved) || breaksLimit next.samples then .drifted else .ok)

theorem take_leaps {w : Window} {s : Synced} {l : Leaps} {c : Option Second} {ours : Int × Int}
    (judged : judge w.leaps s.announced s.begun s.ended = .ok (l, c))
    (ranged : range s.taken s.taken.moment w.drift = some ours) : (take w s).1.leaps = l := by
  simp only [take, judged, ranged, Window.next]
  split <;> rfl

/-- `Sampled::taking`: the window a clock is built with, or none where the
build fails. -/
def taking (s : Synced) : Option Window :=
  match judge ⟨none, none⟩ s.announced s.begun s.ended with
  | .error _ => none
  | .ok (leaps, _) => some ⟨[], s.taken, leaps⟩

/-! ## A clock's history -/

/-- One thing done under the clock's lock: a sync that began at the instant
`start` and stored its sample at `stored`, or a reading of the moment `m`,
taken at the instant `p`. -/
inductive Event where
  | sync (start stored : Nat) (s : Synced)
  | read (m : Moment) (p : Nat)

def step (w : Window) : Event → Window
  | .sync _ _ s => (take w s).1
  | .read _ _ => w

def run (w : Window) (es : List Event) : Window := es.foldl step w

/-- The raw readings a history hands the floor, each with its instant. -/
def raws (w : Window) : List Event → List Floor.Read
  | [] => []
  | .sync _ _ s :: es => raws (take w s).1 es
  | .read m p :: es =>
    match w.read m with
    | some r => (r, p) :: raws w es
    | none => raws w es

def Event.first : Event → Nat
  | .sync start _ _ => start
  | .read _ p => p

/-- What the lock and the clock give the order of a history: syncs run one at
a time, a reading after a sync's `take` reads its moment later still, and
readings take their moments in order. A reading may take its moment after a
sync stored its sample and before `take`. -/
def Event.Before : Event → Event → Prop
  | .sync _ stored _, e => stored ≤ e.first
  | .read _ p, .read _ q => p < q
  | .read _ _, .sync _ _ _ => True

/-- Each sync stores its sample no earlier than it began. -/
def Event.Sane : Event → Prop
  | .sync start stored _ => start ≤ stored
  | .read _ _ => True

structure Ordered (es : List Event) : Prop where
  pairwise : es.Pairwise Event.Before
  sane : ∀ e ∈ es, e.Sane

theorem mem_raws_read {w : Window} {m : Moment} {p : Nat} {es : List Event} {x : Floor.Read} :
    x ∈ raws w (.read m p :: es) ↔ (∃ r, w.read m = some r ∧ x = (r, p)) ∨ x ∈ raws w es := by
  simp only [raws]
  split <;> rename_i h <;> simp [h]

theorem raws_append (w : Window) (pre post : List Event) :
    raws w (pre ++ post) = raws w pre ++ raws (run w pre) post := by
  induction pre generalizing w with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | sync _ _ s => exact ih (take w s).1
    | read m p =>
      simp only [List.cons_append, raws]
      split <;> simp [ih w, run, Take.step]

/-- A raw reading of a history is one of its reads, with the raw readings
before it. -/
theorem raws_split {es : List Event} {w : Window} {l₁ l₂ : List Floor.Read} {x : Floor.Read}
    (h : raws w es = l₁ ++ x :: l₂) :
    ∃ pre m post, es = pre ++ .read m x.2 :: post ∧ raws w pre = l₁ ∧
      (run w pre).read m = some x.1 := by
  induction es generalizing w l₁ with
  | nil => simp [raws] at h
  | cons e rest ih =>
    cases e with
    | sync start stored s =>
      obtain ⟨pre, m, post, rfl, before, got⟩ := ih (w := (take w s).1) h
      exact ⟨.sync start stored s :: pre, m, post, rfl, before, got⟩
    | read m p =>
      cases got : w.read m with
      | none =>
        simp only [raws, got] at h
        obtain ⟨pre, m', post, rfl, before, got'⟩ := ih h
        exact ⟨.read m p :: pre, m', post, rfl, by simp only [raws, got, before], got'⟩
      | some r =>
        simp only [raws, got] at h
        cases l₁ with
        | nil =>
          cases h
          exact ⟨[], m, rest, rfl, rfl, got⟩
        | cons y l₁ =>
          rw [List.cons_append] at h
          injection h with head tail
          obtain ⟨pre, m', post, rfl, before, got'⟩ := ih tail
          exact ⟨.read m p :: pre, m', post, rfl, by simp only [raws, got, before, head], got'⟩

theorem raws_instants {es : List Event} {w : Window} {x : Floor.Read} (h : x ∈ raws w es) :
    ∃ m, Event.read m x.2 ∈ es := by
  induction es generalizing w with
  | nil => cases h
  | cons e rest ih =>
    cases e with
    | sync start stored s =>
      obtain ⟨m, hm⟩ := ih h
      exact ⟨m, List.mem_cons_of_mem _ hm⟩
    | read m p =>
      rcases mem_raws_read.mp h with ⟨_, _, rfl⟩ | h
      · exact ⟨m, List.mem_cons_self⟩
      · obtain ⟨m', hm⟩ := ih h
        exact ⟨m', List.mem_cons_of_mem _ hm⟩

/-- The readings reach the floor in the order their moments were taken. -/
theorem raws_sorted {es : List Event} {w : Window} (order : es.Pairwise Event.Before) :
    (raws w es).Pairwise fun a b => a.2 < b.2 := by
  induction es generalizing w with
  | nil => exact .nil
  | cons e rest ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp order
    cases e with
    | sync start stored s => exact ih tail
    | read m p =>
      simp only [raws]
      split
      · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih tail⟩
        obtain ⟨m', hm⟩ := raws_instants hx
        exact head _ hm
      · exact ih tail

theorem raws_locked {es : List Event} {w : Window} (order : es.Pairwise Event.Before) :
    Floor.Locked (raws w es) := by
  intro i j _ _ _ _ hi hj lt
  obtain ⟨il, rfl, rfl⟩ : ∃ h : i < (raws w es).length, (raws w es)[i].1 = _ ∧
      (raws w es)[i].2 = _ := by
    obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.mp hi
    exact ⟨h, by rw [e], by rw [e]⟩
  obtain ⟨jl, e⟩ := List.getElem?_eq_some_iff.mp hj
  have := List.pairwise_iff_getElem.mp (raws_sorted (w := w) order) i j il jl lt
  rw [e] at this
  exact this

/-- Every raw reading is one a window gave. -/
theorem raws_from_read {es : List Event} {w : Window} {x : Floor.Read} (h : x ∈ raws w es) :
    ∃ (w' : Window) (m : Moment), w'.read m = some x.1 := by
  induction es generalizing w with
  | nil => cases h
  | cons e rest ih =>
    cases e with
    | sync start stored s => exact ih h
    | read m p =>
      rcases mem_raws_read.mp h with ⟨r, hr, rfl⟩ | h
      · exact ⟨w, m, hr⟩
      · exact ih h

/-- G1 for every raw reading, on no assumption. -/
theorem raws_wellFormed {es : List Event} {w : Window} {x : Floor.Read} (h : x ∈ raws w es) :
    x.1.earliest ≤ x.1.latest := by
  obtain ⟨_, _, read⟩ := raws_from_read h
  exact now_wellFormed read

/-- G15 for every raw reading, on no assumption. -/
theorem raws_capped {es : List Event} {w : Window} {x : Floor.Read} (h : x ∈ raws w es) :
    x.1.Capped := by
  obtain ⟨_, _, read⟩ := raws_from_read h
  exact now_capped read

/- A second sample that overlaps is kept beside the first. One a second off is
kept too: the two measure past the drift limit, and the fresh one alone would
be unmeasured (E43). -/
private def first : Window := ⟨[], ⟨⟨0, 1000⟩, at' 1000000 1000000 0⟩, ⟨none, none⟩⟩

private def second' (offset : Int) : Synced := ⟨⟨⟨offset, 1000⟩, at' 2000000 2000000 0⟩, 0, 0, none⟩

example : (take first (second' 0)).1.samples.length = 2 ∧ (take first (second' 0)).2 = .ok := by
  decide

example : (take first (second' 1000000000)).1.samples.length = 2 ∧
    (take first (second' 1000000000)).2 = .drifted := by decide

end BoundedClock.Take
