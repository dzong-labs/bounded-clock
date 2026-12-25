import BoundedClock.Now

/-!
# The Linux clock's carry

`LinuxClock` reads the kernel's bound, which doesn't cover a step of the
system clock the kernel wasn't told of (A6). Each reading compares the
system clock with the monotonic clock since a reference moment, in
`Reference` in `linux.rs`. A divergence past what both moments' uncertainties
explain is a step: the most it can be is carried, by `Carry` in `wall.rs`,
and the moment becomes the reference. A smaller one isn't carried; the
reading widens by the most it can be, and the reference stays, until a
moment sharp enough replaces it and carries that. `settle` releases the carry
once chrony has measured after it: every sample of every source that has any
postdates the latest carry, and chrony has made a reference update since that
was seen, resting only on sources that were checked. `wall::reading` turns
the kernel's bound, widened so, into a reading.

A change in the time suspended since the reference, as `Moment::suspended_before`
tells it, carries more than any bound, so no reading is served until the carry
is released.

The system clock runs `d` ahead of the monotonic clock, which a time service
slews with it, so only a step changes `d`. `run_covers` proves the widening
covers how far `d` has moved since any earlier reference moment. That the
kernel's bound covers the system clock's error but for that movement is A12,
and trusted.
-/

namespace BoundedClock.Carry

open Sample Taken

/-- `Carry`: the steps carried, and the monotonic time of the latest. -/
structure Carry where
  steps : Int
  since : Int
  deriving DecidableEq

def Carry.Valid (c : Carry) : Prop := 0 ≤ c.steps ∧ c.steps ≤ u64Max

/-- `Carry::default()`. -/
def start : Carry := ⟨0, 0⟩

/-- `Carry::steps`. -/
def carried (c : Carry) : Int := c.steps

/-- `Carry::next`. -/
def next (c : Carry) (size now : Int) : Carry :=
  if 0 < size then ⟨min u64Max (c.steps + size), max c.since now⟩ else c

/-- At the reading that sees it, a step adds to what's carried, saturating at
`u64::MAX`, and a reading with no step leaves it as it is. -/
theorem next_carried {c : Carry} (v : c.Valid) {size : Int} (hs : 0 ≤ size) (now : Int) :
    carried (next c size now) = min u64Max (carried c + size) := by
  unfold Carry.Valid u64Max at *
  unfold next carried
  split
  · rfl
  · omega

/-- A source with samples, by address, and the age in seconds of its oldest:
`since_sample` plus `span_seconds`. -/
structure Source where
  address : Nat
  oldest : Int

/-- `chrony::Report`: the mark of chrony's latest reference update, whether
it selects a source, and the sources that have samples. -/
structure Report where
  update : Int
  synced : Bool
  sources : List Source

/-- `linux::Watch`: the step it watches, when its latest read began, and
that read's update and sources. -/
structure Watch where
  since : Int
  read : Int
  update : Int
  sources : List Nat
  deriving DecidableEq

def second : Int := 1000000000

def ms : Int := 1000000

def slackSeconds : Int := 2

/-- `READ_GAP`. -/
def readGap : Int := 2 * second

/-- chrony selects a source, and every sample of every source that has any
postdates a step `age` seconds old, with `slack` seconds to spare. -/
def postdated (r : Report) (slack age : Int) : Bool :=
  r.synced && r.sources.all fun s => decide (s.oldest + slack < age)

def addresses (r : Report) : List Nat := r.sources.map (·.address)

def age (c : Carry) (now : Int) : Int := max 0 (now - c.since) / second

/-- `SLACK_SECONDS` and the steps carried, rounded up to a second. -/
def slackOf (c : Carry) : Int := min u64Max (slackSeconds + (c.steps + second - 1) / second)

/-- A watch still in force at a read that ends at `ended`: for the latest
step, its last read close enough, and no source new to it. -/
def kept (c : Carry) (r : Report) (ended : Int) (w : Watch) : Bool :=
  decide (w.since = c.since) && decide (ended - w.read ≤ readGap) &&
    (addresses r).all (w.sources.contains ·)

/-- `linux::settle`, for a read that began at `started` and ended at `ended`. -/
def settle (c : Carry) (w : Option Watch) (r : Report) (started ended : Int) :
    Carry × Option Watch :=
  if c.steps = 0 ∨ postdated r (slackOf c) (age c started) = false then (c, none)
  else
    match w.filter (kept c r ended) with
    | some w =>
      if w.update = r.update then (c, some { w with read := started }) else (start, none)
    | none => (c, some ⟨c.since, started, r.update, addresses r⟩)

/-- `settle` either leaves the carry as it is or releases it whole. -/
theorem settle_carry (c : Carry) (w : Option Watch) (r : Report) (started ended : Int) :
    (settle c w r started ended).1 = c ∨ (settle c w r started ended).1 = start := by
  unfold settle
  split
  · exact Or.inl rfl
  · split
    · split
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact Or.inl rfl

theorem settle_guard {c : Carry} {r : Report} {started : Int}
    (hp : ¬(c.steps = 0 ∨ postdated r (slackOf c) (age c started) = false)) :
    c.steps ≠ 0 ∧ postdated r (slackOf c) (age c started) = true := by
  refine ⟨fun h0 => hp (Or.inl h0), ?_⟩
  cases hq : postdated r (slackOf c) (age c started)
  · exact absurd (Or.inr hq) hp
  · rfl

theorem postdated_true {r : Report} {slack age : Int} (h : postdated r slack age = true) :
    r.synced = true ∧ ∀ s ∈ r.sources, s.oldest + slack < age := by
  simp only [postdated, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h

theorem kept_true {c : Carry} {r : Report} {ended : Int} {w : Watch}
    (h : kept c r ended w = true) :
    w.since = c.since ∧ ended - w.read ≤ readGap ∧ ∀ a ∈ addresses r, a ∈ w.sources := by
  simp only [kept, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- A12's rule: `settle` releases a carry only when chrony selects a source,
every sample of every source that has any postdates the latest step, and
a watch begun after that step, before chrony's next reference update, whose
last read began within `READ_GAP` of this one's end, had checked every one
of those sources. -/
theorem settle_releases_only_when_measured {c : Carry} {w : Option Watch} {r : Report}
    {started ended : Int} (h : (settle c w r started ended).1 ≠ c) :
    c.steps ≠ 0 ∧ r.synced = true ∧ (∀ s ∈ r.sources, s.oldest + slackOf c < age c started) ∧
      ∃ w₀, w = some w₀ ∧ w₀.since = c.since ∧ ended - w₀.read ≤ readGap ∧
        w₀.update ≠ r.update ∧ ∀ a ∈ addresses r, a ∈ w₀.sources := by
  unfold settle at h
  split at h
  · exact absurd rfl h
  · rename_i hp
    obtain ⟨hs, hq⟩ := settle_guard hp
    obtain ⟨hsy, hall⟩ := postdated_true hq
    refine ⟨hs, hsy, hall, ?_⟩
    split at h
    · rename_i w₀ hf
      rw [Option.filter_eq_some_iff] at hf
      obtain ⟨rfl, hk⟩ := hf
      obtain ⟨h1, h2, h3⟩ := kept_true hk
      split at h
      · exact absurd rfl h
      · rename_i hne
        exact ⟨w₀, rfl, h1, h2, hne, h3⟩
    · exact absurd rfl h

/-- A watch `settle` returns is the one it was given, kept until chrony's
next reference update with this read's start, or one begun now, for the
latest step, from sources whose every sample postdates it. -/
theorem settle_watch {c : Carry} {w : Option Watch} {r : Report} {started ended : Int}
    {w' : Watch} (h : (settle c w r started ended).2 = some w') :
    (∃ w₀, w = some w₀ ∧ w' = { w₀ with read := started } ∧ w₀.since = c.since ∧
        w₀.update = r.update) ∨
      (w' = ⟨c.since, started, r.update, addresses r⟩ ∧
        postdated r (slackOf c) (age c started) = true) := by
  unfold settle at h
  split at h
  · cases h
  · rename_i hp
    have hq := (settle_guard hp).2
    split at h
    · rename_i w₀ hf
      rw [Option.filter_eq_some_iff] at hf
      obtain ⟨rfl, hk⟩ := hf
      split at h
      · rename_i heq
        cases h
        exact Or.inl ⟨w₀, rfl, rfl, (kept_true hk).1, heq⟩
      · cases h
    · cases h
      exact Or.inr ⟨rfl, hq⟩

example : settle ⟨5 * ms, 0⟩ none ⟨100, true, [⟨1, 3⟩]⟩ (5 * second) (5 * second) =
    (⟨5 * ms, 0⟩, none) := by decide
example : settle ⟨5 * ms, 0⟩ none ⟨100, true, [⟨1, 3⟩]⟩ (10 * second) (10 * second) =
    (⟨5 * ms, 0⟩, some ⟨0, 10 * second, 100, [1]⟩) := by decide
example : settle ⟨5 * ms, 0⟩ none ⟨100, false, [⟨1, 3⟩]⟩ (10 * second) (10 * second) =
    (⟨5 * ms, 0⟩, none) := by decide
example : settle ⟨5 * ms, 0⟩ (some ⟨0, 10 * second, 100, [1]⟩) ⟨101, true, [⟨1, 0⟩]⟩
    (11 * second) (12 * second) = (start, none) := by decide
example : settle ⟨5 * ms, 0⟩ (some ⟨0, 10 * second, 100, [1]⟩) ⟨101, true, [⟨1, 0⟩]⟩
    (11 * second) (12 * second + 1) =
    (⟨5 * ms, 0⟩, some ⟨0, 11 * second, 101, [1]⟩) := by decide
example : settle ⟨5 * ms, 0⟩ (some ⟨0, 10 * second, 100, [1]⟩) ⟨101, true, [⟨1, 0⟩, ⟨2, 0⟩]⟩
    (11 * second) (11 * second) =
    (⟨5 * ms, 0⟩, some ⟨0, 11 * second, 101, [1, 2]⟩) := by decide

/-- A `Moment`, as the step comparison reads it: `atMost` and `atLeast` are
`suspended_at_most` and `suspended_at_least`. -/
structure Point where
  wall : Int
  monotonic : Int
  uncertainty : Int
  atMost : Int
  atLeast : Int
  deriving DecidableEq

/-- `linux::Reference`: the moment readings are compared with, and the carry. -/
structure Reference where
  moment : Point
  carry : Carry
  deriving DecidableEq

/-- `u64::div_ceil(2)`. -/
def half (u : Int) : Int := (u + 1) / 2

def fuzz (r n : Point) : Int := min u64Max (half r.uncertainty + half n.uncertainty)

def sharperBy : Int := 10000

/-- The new moment is sharp enough to replace the reference. -/
def sharper (r n : Point) : Prop :=
  min u64Max (min u64Max (n.uncertainty * 2) + sharperBy) < r.uncertainty

instance (r n : Point) : Decidable (sharper r n) := by unfold sharper; infer_instance

/-- The system clock's move against the monotonic clock since the reference. -/
def jump (r n : Point) : Int := n.wall - r.wall - max 0 (n.monotonic - r.monotonic)

/-- `Moment::suspended_before`: the time suspended has certainly changed. -/
def suspends (r n : Point) : Prop := r.atMost < n.atLeast ∨ n.atMost < r.atLeast

instance (r n : Point) : Decidable (suspends r n) := by unfold suspends; infer_instance

/-- Past any bound `wall::reading` takes. -/
def penalty (r n : Point) : Int := if suspends r n then Now.maxBound + 1 else 0

/-- The most the system clock can have moved since the reference, and past any
bound across a suspend. -/
def reach (r n : Point) : Int :=
  min u64Max (min u64Max (min u64Max (max (jump r n) (-jump r n)) + fuzz r n) + penalty r n)

/-- A suspend, a new moment sharp enough, or the divergence past the fuzz. -/
def replaced (r n : Point) : Prop :=
  suspends r n ∨ sharper r n ∨ fuzz r n < max (jump r n) (-jump r n)

instance (r n : Point) : Decidable (replaced r n) := by unfold replaced; infer_instance

/-- What `Reference::next` carries: nothing keeps the reference. -/
def size (r n : Point) : Int := if replaced r n then reach r n else 0

/-- The reference's moment after `n`: the least upper bound on the time
suspended since the last suspend seen. -/
def keptMoment (r n : Point) : Point :=
  let m := if replaced r n then n else r
  if suspends r n then m else { m with atMost := min r.atMost n.atMost }

/-- When the carry dates from: after a suspend, the latest end of the moment. -/
def since (r n : Point) : Int :=
  if suspends r n then min u64Max (n.monotonic + half n.uncertainty) else n.monotonic

/-- `Reference::next`. -/
def advance (t : Reference) (n : Point) : Reference :=
  ⟨keptMoment t.moment n, next t.carry (size t.moment n) (since t.moment n)⟩

/-- What the reading at `n` widens the kernel's bound by: the steps carried
before it, and `reach`; `none` for `Jumped`. -/
def widen (t : Reference) (n : Point) : Option Int :=
  (step (jump t.moment n) (fuzz t.moment n) 0).map fun _ =>
    min u64Max (carried t.carry + reach t.moment n)

/-- `d` is how far the system clock was ahead of the monotonic clock when the
moment read it, which it did within half the moment's uncertainty. -/
def Near (n : Point) (d : Int) : Prop :=
  0 ≤ n.uncertainty ∧ n.uncertainty ≤ u64Max ∧
    n.wall - n.monotonic - d ≤ half n.uncertainty ∧ d - (n.wall - n.monotonic) ≤ half n.uncertainty

instance (n : Point) (d : Int) : Decidable (Near n d) := by unfold Near; infer_instance

/-- `x` is how far apart `a` and `b` are. -/
def apart (a b : Int) : Int := max (a - b) (b - a)

/-- The clock, and what it can't see: `d` at the reference's moment, and
`past`, `d` at each reference moment since the last release. -/
structure World where
  clock : Reference
  d : Int
  past : List Int

inductive Event where
  /-- A reading, or a status, which keeps nothing and so isn't one. -/
  | read (n : Point) (d : Int)
  /-- The cross-check's widening, `Carry::covering`. -/
  | raise (size now : Int)
  /-- `settle` releasing the carry. -/
  | release

/-- A release forgets the reference moments before the current one: the
hypothesis on chrony, that its estimate has by then taken in `d`'s movement
up to the reference moment, and no further than a reference moment.
`Linux.lean` supplies it, by `refresh_keeps` and `Seen`. -/
def World.step (w : World) : Event → World
  | .read n d =>
    if replaced w.clock.moment n then ⟨advance w.clock n, d, d :: w.past⟩
    else { w with clock := advance w.clock n }
  | .raise s now => { w with clock := { w.clock with carry := next w.clock.carry s now } }
  | .release => ⟨{ w.clock with carry := start }, w.d, [w.d]⟩

theorem step_read_clock (w : World) (n : Point) (d : Int) :
    (w.step (.read n d)).clock = advance w.clock n := by
  simp only [World.step]
  split <;> rfl

def World.run (w : World) (es : List Event) : World := es.foldl World.step w

/-- `State::new`. -/
def prime (n : Point) (d : Int) : World := ⟨⟨n, start⟩, d, [d]⟩

/-- Every moment reads the system clock as `Near` says, the monotonic clock
never goes back, and the cross-check only raises the carry. -/
def Honest : Int → List Event → Prop
  | _, [] => True
  | last, .read n d :: rest => Near n d ∧ last ≤ n.monotonic ∧ Honest n.monotonic rest
  | last, .raise s _ :: rest => 0 ≤ s ∧ Honest last rest
  | last, .release :: rest => Honest last rest

structure Invariant (w : World) : Prop where
  near : Near w.clock.moment w.d
  valid : w.clock.carry.Valid
  /-- The carry holds how far `d` has moved since each past reference. -/
  within : ∀ a ∈ w.past, min i64Max (apart w.d a) ≤ w.clock.carry.steps

theorem prime_invariant {n : Point} {d : Int} (h : Near n d) : Invariant (prime n d) := by
  refine ⟨h, ?_, ?_⟩
  · simp only [prime, start, Carry.Valid, u64Max]
    omega
  · intro a ha
    simp only [prime, List.mem_singleton] at ha ⊢
    subst ha
    unfold apart start i64Max
    dsimp only
    omega

theorem next_valid {c : Carry} (v : c.Valid) (s now : Int) :
    (next c s now).Valid ∧ c.steps ≤ (next c s now).steps := by
  unfold Carry.Valid u64Max at *
  unfold next u64Max
  split
  · dsimp only
    omega
  · omega

theorem fuzz_nonneg {r n : Point} (hr : 0 ≤ r.uncertainty) (hn : 0 ≤ n.uncertainty) :
    0 ≤ fuzz r n := by
  unfold fuzz half u64Max
  omega

theorem penalty_nonneg (r n : Point) : 0 ≤ penalty r n := by
  unfold penalty Now.maxBound
  split <;> omega

theorem reach_nonneg {r n : Point} (hr : 0 ≤ r.uncertainty) (hn : 0 ≤ n.uncertainty) :
    0 ≤ reach r n := by
  have := fuzz_nonneg hr hn
  have := penalty_nonneg r n
  unfold reach u64Max
  omega

theorem size_nonneg {r n : Point} (hr : 0 ≤ r.uncertainty) (hn : 0 ≤ n.uncertainty) :
    0 ≤ size r n := by
  have := reach_nonneg hr hn
  unfold size
  split <;> omega

/-- A widening `wall::reading` can take comes with no suspend since the
reference, and no carry past it. -/
theorem served {t : Reference} {n : Point} (hc : 0 ≤ t.carry.steps) (hr : 0 ≤ t.moment.uncertainty)
    (hn : 0 ≤ n.uncertainty) (h : min u64Max (carried t.carry + reach t.moment n) ≤ Now.maxBound) :
    ¬suspends t.moment n ∧ t.carry.steps ≤ Now.maxBound := by
  have := reach_nonneg hr hn
  have := fuzz_nonneg hr hn
  refine ⟨fun s => ?_, by unfold carried Now.maxBound u64Max at *; omega⟩
  have : penalty t.moment n = Now.maxBound + 1 := ite_eq_left s
  unfold reach carried Now.maxBound u64Max at *
  omega

theorem kept_near {r n : Point} {d : Int} (h : Near (if replaced r n then n else r) d) :
    Near (keptMoment r n) d := by
  unfold keptMoment
  dsimp only
  split <;> exact h

theorem kept_monotonic (r n : Point) :
    (keptMoment r n).monotonic = (if replaced r n then n else r).monotonic := by
  unfold keptMoment
  dsimp only
  split <;> rfl

/-- `reach` is as far as `d` has moved since the reference. -/
theorem reach_covers {r n : Point} {dr dn : Int} (hr : Near r dr) (hn : Near n dn)
    (le : r.monotonic ≤ n.monotonic) : min i64Max (apart dn dr) ≤ reach r n := by
  have := penalty_nonneg r n
  unfold Near half at hr hn
  unfold apart reach jump fuzz half u64Max i64Max at *
  omega

theorem step_invariant {w : World} (inv : Invariant w) {e : Event} {rest : List Event}
    (honest : Honest w.clock.moment.monotonic (e :: rest)) : Invariant (w.step e) := by
  have v := inv.valid
  cases e with
  | read n d =>
    obtain ⟨near, le, _⟩ := honest
    have hs := size_nonneg (r := w.clock.moment) (n := n) inv.near.1 near.1
    have raised := next_valid v (size w.clock.moment n) (since w.clock.moment n)
    simp only [World.step]
    split
    · rename_i h
      have moved : Near (advance w.clock n).moment d :=
        kept_near (by rw [ite_eq_left h]; exact near)
      have carry : (advance w.clock n).carry.steps =
          min u64Max (w.clock.carry.steps + reach w.clock.moment n) := by
        have sized : size w.clock.moment n = reach w.clock.moment n := ite_eq_left h
        rw [← sized]
        exact next_carried inv.valid hs (since w.clock.moment n)
      have covers := reach_covers inv.near near le
      refine ⟨moved, by unfold advance; exact raised.1, ?_⟩
      intro a mem
      dsimp only at mem ⊢
      rw [carry]
      unfold Carry.Valid at v
      rcases List.mem_cons.mp mem with rfl | mem
      · unfold apart i64Max u64Max at *
        omega
      · have := inv.within a mem
        unfold apart i64Max u64Max at *
        omega
    · rename_i h
      have same : (advance w.clock n).carry = w.clock.carry := by
        have sized : size w.clock.moment n = 0 := ite_eq_right h
        unfold advance next
        rw [sized]
        rfl
      refine ⟨kept_near (by rw [ite_eq_right h]; exact inv.near), by rw [same]; exact v, ?_⟩
      intro a mem
      dsimp only at mem ⊢
      rw [same]
      exact inv.within a mem
  | raise s now =>
    have raised := next_valid v s now
    exact ⟨inv.near, raised.1, fun a ha => Int.le_trans (inv.within a ha) raised.2⟩
  | release =>
    refine ⟨inv.near, ?_, ?_⟩
    · simp only [World.step, start, Carry.Valid, u64Max]
      omega
    · intro a ha
      simp only [World.step, List.mem_singleton] at ha ⊢
      subst ha
      unfold apart start i64Max
      dsimp only
      omega

theorem step_honest {w : World} {e : Event} {rest : List Event}
    (honest : Honest w.clock.moment.monotonic (e :: rest)) :
    Honest (w.step e).clock.moment.monotonic rest := by
  have weaken : ∀ (es : List Event) (a b : Int), a ≤ b → Honest b es → Honest a es := by
    intro es
    induction es with
    | nil => intros; trivial
    | cons e es ih =>
      intro a b le h
      cases e with
      | read n d => exact ⟨h.1, Int.le_trans le h.2.1, h.2.2⟩
      | raise s now => exact ⟨h.1, ih a b le h.2⟩
      | release => exact ih a b le h
  cases e with
  | read n d =>
    obtain ⟨_, le, tail⟩ := honest
    have moved : (advance w.clock n).moment.monotonic =
        (if replaced w.clock.moment n then n else w.clock.moment).monotonic :=
      kept_monotonic _ _
    simp only [World.step]
    split
    · rename_i h
      rw [ite_eq_left h] at moved
      dsimp only
      rw [moved]
      exact tail
    · rename_i h
      rw [ite_eq_right h] at moved
      dsimp only
      rw [moved]
      exact weaken _ _ _ le tail
  | raise s now => exact honest.2
  | release => exact honest

theorem run_invariant {w : World} (inv : Invariant w) {es post : List Event}
    (honest : Honest w.clock.moment.monotonic (es ++ post)) :
    Invariant (w.run es) ∧ Honest (w.run es).clock.moment.monotonic post := by
  induction es generalizing w with
  | nil => exact ⟨inv, honest⟩
  | cons e es ih => exact ih (step_invariant inv honest) (step_honest honest)

/-- E20: a reading that doesn't fault widens the kernel's bound by at least
what's carried and how far `d` has moved since the reference. `assess` faults
a widening past `MAX_BOUND`. -/
theorem widen_covers {w : World} (inv : Invariant w) {n : Point} {d x : Int} (near : Near n d)
    (le : w.clock.moment.monotonic ≤ n.monotonic) (h : widen w.clock n = some x)
    (cap : x ≤ Now.maxBound) {a : Int} (mem : a ∈ d :: w.past) : apart d a ≤ x := by
  simp only [widen, Option.map_eq_some_iff] at h
  obtain ⟨_, _, rfl⟩ := h
  have v := inv.valid
  unfold Carry.Valid at v
  have covers := reach_covers inv.near near le
  have self := reach_nonneg (r := w.clock.moment) (n := n) inv.near.1 near.1
  rcases List.mem_cons.mp mem with rfl | mem
  · unfold apart carried u64Max at *
    omega
  · have := inv.within a mem
    unfold apart carried Now.maxBound i64Max u64Max at *
    omega

/-- The step comparison, over any run of readings, replaced references and
releases: a reading that doesn't fault widens the kernel's bound by at least
how far the system clock has moved against the monotonic clock since any
reference moment since the last release, its own included. -/
theorem run_covers {m n : Point} {dm d x a : Int} {es : List Event} (start : Near m dm)
    (honest : Honest m.monotonic (es ++ [.read n d]))
    (h : widen ((prime m dm).run es).clock n = some x) (cap : x ≤ Now.maxBound)
    (mem : a ∈ d :: ((prime m dm).run es).past) : apart d a ≤ x := by
  obtain ⟨inv, near, le, _⟩ := run_invariant (w := prime m dm) (prime_invariant start)
    (es := es) (post := [.read n d]) honest
  exact widen_covers inv near le h cap mem

private def primed : Point := ⟨0, 0, 8 * ms, 0, 0⟩
private def sharp : Point := ⟨second, second, 100, 0, 0⟩
private def stepped5 : Point := ⟨2 * second + 5 * ms, 2 * second, 100, 0, 0⟩
private def later : Point := ⟨3 * second + 5 * ms, 3 * second, 100, 0, 0⟩
private def history : List Event :=
  [.read sharp 0, .read stepped5 (5 * ms), .release, .read later (5 * ms)]

/-- A run that meets every hypothesis: a clock primed on a fuzzy moment
replaces it with a sharp one, carrying its fuzz, then carries a 5 ms step,
releases both, and reads. -/
theorem a_run_with_a_replacement_a_step_and_a_release :
    Near primed 0 ∧ Honest primed.monotonic (history ++ [.read later (5 * ms)]) ∧
      ((prime primed 0).run [.read sharp 0]).clock.carry.steps = 4000050 ∧
      ((prime primed 0).run [.read sharp 0, .read stepped5 (5 * ms)]).clock.carry.steps =
        9000150 ∧
      ((prime primed 0).run history).past = [5 * ms] ∧
      widen ((prime primed 0).run history).clock later = some 100 := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, by decide⟩
  simp only [history, List.cons_append, List.nil_append, Honest]
  decide

/-- The known limitation, E53 in `docs/assume-guarantee.md`: a step no
reading sees, which chrony takes in and a later step undoes, is missed. `d`
returns to where the reference has it, so nothing widens, while chrony's
estimate stands 5 ms off, at no reference moment. -/
theorem unseen_step_undone_is_missed :
    ∃ (m n : Point) (d a x : Int), Near m d ∧ Near n d ∧ m.monotonic ≤ n.monotonic ∧
      widen (prime m d).clock n = some x ∧ a ∉ d :: (prime m d).past ∧ x < apart d a :=
  ⟨⟨0, 0, 0, 0, 0⟩, ⟨second, second, 0, 0, 0⟩, 0, 5 * ms, 0, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-- `wall::reading`. -/
def reading (at' bound : Int) : Option Span :=
  if Now.maxBound < bound then none
  else some ⟨Now.clamp (at' - bound), Now.clamp (at' + bound)⟩

theorem reading_bound {at' bound : Int} {r : Span} (h : reading at' bound = some r) :
    bound ≤ Now.maxBound := by
  unfold reading at h
  split at h
  · cases h
  · omega

example : reading 5 7 = some ⟨0, 12⟩ := by decide
example : reading (u64Max - 1) 7 = some ⟨18446744073709551607, 18446744073709551615⟩ := by decide
example : reading 5 (Now.maxBound + 1) = none := by decide

/-- G1 on the Linux path: `LinuxClock::reading` returns only what
`wall::reading` gives, and that's well formed. -/
theorem reading_wellFormed {at' bound : Int} {r : Span} (hb : 0 ≤ bound) (hx : at' ≤ u64Max)
    (h : reading at' bound = some r) : r.earliest ≤ r.latest := by
  unfold reading at h
  split at h
  · cases h
  · cases h
    unfold Now.clamp toU64
    unfold u64Max at *
    dsimp only
    split <;> split <;> omega

/-- E8, E9: the reading holds actual time when the bound does, since actual
time is a `Nanos` (A9). -/
theorem reading_brackets {at' bound τ : Int} {r : Span} (held : at' - bound ≤ τ ∧ τ ≤ at' + bound)
    (nanos : 0 ≤ τ ∧ τ ≤ u64Max) (h : reading at' bound = some r) : r.Brackets τ.toNat := by
  unfold reading at h
  split at h
  · cases h
  · cases h
    unfold Span.Brackets Now.clamp toU64
    unfold u64Max at *
    dsimp only
    constructor <;> split <;> omega

end BoundedClock.Carry
