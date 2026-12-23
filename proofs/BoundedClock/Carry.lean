import BoundedClock.Now

/-!
# The Linux clock's carry

`LinuxClock` reads the kernel's bound, which doesn't cover a step of the
system clock the kernel wasn't told of (A6). Each reading compares the
system clock with the monotonic clock since the last; `stepped` takes the
divergence past both moments' uncertainty as a step, and `Carry` in
`wall.rs` keeps it whole in the bound of every later reading. `settle` in
`linux.rs` releases it once chrony has measured after the step: every
sample of every source chrony combines postdates the latest step, and
chrony has made a reference update since that was seen, resting only on
sources that were checked. `wall::reading` turns the kernel's bound, widened
by the carry and the uncertainty, into a reading.

That the kernel's bound covers the system clock's error once chrony's
latest update rests only on samples taken after the last step is A12, and
trusted. What's proved here is that the carry does what
`docs/specs/clock.md` says of it.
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
  if 0 < size then ⟨min u64Max (c.steps + size), now⟩ else c

/-- A run of readings, each a step's size and the monotonic time. -/
def run (c : Carry) : List (Int × Int) → Carry
  | [] => c
  | (size, now) :: rest => run (next c size now) rest

private def ms : Int := 1000000

example : carried (run start [(8 * ms, 0), (0, 10), (2 * ms, 20 * ms)]) = 10 * ms := by decide
example : (run start [(8 * ms, 0), (0, 10), (2 * ms, 20 * ms)]).since = 20 * ms := by decide

/-- At the reading that sees it, a step adds to what's carried, saturating at
`u64::MAX`, and a reading with no step leaves it as it is. -/
theorem next_carried {c : Carry} (v : c.Valid) {size : Int} (hs : 0 ≤ size) (now : Int) :
    carried (next c size now) = min u64Max (carried c + size) := by
  unfold Carry.Valid u64Max at *
  unfold next carried
  split
  · rfl
  · omega

/-- A step stays whole through any readings with no step. -/
theorem held (c : Carry) {es : List (Int × Int)} (sizes : ∀ e ∈ es, e.1 = 0) : run c es = c := by
  induction es generalizing c with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨size, now⟩ := e
    have hz : size = 0 := sizes _ List.mem_cons_self
    subst hz
    simp only [run, next, Int.lt_irrefl, ↓reduceIte]
    exact ih c fun e he => sizes e (List.mem_cons_of_mem _ he)

/-- A source chrony could combine, reachable or selectable, by address, and
the age in seconds of its oldest sample: `since_sample` plus `span_seconds`. -/
structure Source where
  address : Nat
  oldest : Int

/-- `chrony::Report`: the mark of chrony's latest reference update, whether
it selects a source, and the sources it could combine. -/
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

def slackSeconds : Int := 2

/-- `READ_GAP`. -/
def readGap : Int := 2 * second

/-- chrony selects a source, and every sample of every source it could
combine postdates a step `age` seconds old, with `slack` seconds to spare. -/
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
every sample of every source it could combine postdates the latest step, and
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

/-- `wall::stepped`: the divergence `wall::step` widens by, less both moments'
uncertainty, when it's past that uncertainty; a jump's whole size. -/
def stepped (j s : Int) : Int :=
  match step j s 0 with
  | some widen => let d := max 0 (widen - s); if s < d then d else 0
  | none => max (clampI64 j) (-clampI64 j)

theorem step_some {j s x w : Int} (h : step j s x = some w) : max j (-j) ≤ maxStep + s + x := by
  unfold step at h
  split at h
  · cases h
  · omega

theorem stepped_nonneg (j s : Int) : 0 ≤ stepped j s := by
  unfold stepped
  split
  · dsimp only
    split <;> omega
  · omega

/-- `Last::next` and `LinuxClock::reading`: what a reading widens the
kernel's bound by, from the carry before it, the system clock's jump `j`
against the monotonic clock since the last reading, and both moments'
uncertainty `s`; `none` for `Jumped`. -/
def widen (c : Carry) (j s now : Int) : Option Int :=
  (step j s 0).map fun _ => min u64Max (carried (next c (stepped j s) now) + s)

/-- A6, E20: a reading's widening covers both its own jump and every step
still carried. A reading that doesn't fault has a widening within `MAX_BOUND`,
since `assess` faults past it. -/
theorem widen_covers {c : Carry} (v : c.Valid) {j s w : Int} (hs : 0 ≤ s ∧ s ≤ u64Max)
    (now : Int) (h : widen c j s now = some w) (cap : w ≤ Now.maxBound) :
    max j (-j) ≤ w ∧ carried c ≤ w := by
  simp only [widen, Option.map_eq_some_iff] at h
  obtain ⟨wd, hst, rfl⟩ := h
  rw [next_carried v (stepped_nonneg j s)] at cap ⊢
  have hwd := widen_eq hs.1 (by rw [Int.min_eq_right hs.2]; exact hst)
  have := step_some hst
  unfold Carry.Valid carried at *
  simp only [stepped, hst] at cap ⊢
  unfold Now.maxBound u64Max maxStep at *
  split <;> omega

/-- `wall::reading`. -/
def reading (at' bound : Int) : Option Span :=
  if Now.maxBound < bound then none
  else some ⟨Now.clamp (at' - bound), Now.clamp (at' + bound)⟩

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
