import BoundedClock.Now

/-!
# The Linux clock's carry

`LinuxClock` reads the kernel's bound, which doesn't cover a step of the
system clock the kernel wasn't told of (A6). Each reading compares the
system clock with the monotonic clock since the last; `stepped` takes the
divergence past both moments' uncertainty as a step, and `Carry` in
`wall.rs` keeps it in the bound of every later reading. It begins to shrink
at the second drop of the kernel's bound after the step, since the first may
come from a measurement taken before it, and then shrinks at
`MAX_SLEW_PPM`. `wall::reading` turns the kernel's bound, widened by the
carry and the uncertainty, into a reading.

That the kernel's bound covers the system clock's error but for the steps
carried, and that chrony slews no faster than `MAX_SLEW_PPM` once it has
measured a step, is A6's reading of the kernel's bound, and trusted. What's
proved here is that the carry does what `docs/specs/clock.md` says of it.
-/

namespace BoundedClock.Carry

open Sample Taken

def maxSlewPpm : Int := 83333

/-- `wall::slewed`. -/
def slewed (e : Int) : Int := min u64Max (e * maxSlewPpm / 1000000)

def dropsBeforeDecay : Int := 2

/-- `Carry`: the steps carried, the drops of the kernel's bound seen since
the last step, and the monotonic time the decay began. -/
structure Carry where
  steps : Int
  drops : Int
  since : Option Int
  deriving DecidableEq

def Carry.Valid (c : Carry) : Prop := 0 ≤ c.steps ∧ c.steps ≤ u64Max

/-- `Carry::default()`. -/
def start : Carry := ⟨0, 0, none⟩

/-- `Carry::at`. -/
def carried (c : Carry) (now : Int) : Int :=
  match c.since with
  | some s => max 0 (c.steps - slewed (max 0 (now - s)))
  | none => c.steps

/-- `Carry::next`. -/
def next (c : Carry) (size : Int) (dropped : Bool) (now : Int) : Carry :=
  if 0 < size then ⟨min u64Max (carried c now + size), 0, none⟩
  else if !dropped || c.steps = 0 || c.since.isSome then c
  else
    let drops := min 255 (c.drops + 1)
    ⟨c.steps, drops, if dropsBeforeDecay ≤ drops then some now else none⟩

/-- A run of readings, each a step's size, whether the kernel's bound
dropped, and the monotonic time. -/
def run (c : Carry) : List (Int × Bool × Int) → Carry
  | [] => c
  | (size, dropped, now) :: rest => run (next c size dropped now) rest

def dropsIn (es : List (Int × Bool × Int)) : Int := (es.filter (·.2.1)).length

private def ms : Int := 1000000

example : carried (run start [(8 * ms, false, 0), (0, true, 10), (0, true, 20 * ms)]) (20 * ms) =
    8 * ms := by decide
example : carried (run start [(8 * ms, false, 0), (0, true, 10), (0, true, 20 * ms)]) (68 * ms) =
    4000016 := by decide
example : carried (run start [(8 * ms, false, 0), (0, true, 10), (0, true, 20 * ms)]) (117 * ms) =
    0 := by decide
example : run ⟨8 * ms, 2, some 0⟩ [(2 * ms, false, 48 * ms)] = ⟨4000016 + 2 * ms, 0, none⟩ := by
  decide

theorem slewed_mono {e e' : Int} (h : e ≤ e') : slewed e ≤ slewed e' := by
  have := Int.ediv_le_ediv (c := 1000000) (by decide)
    (Int.mul_le_mul_of_nonneg_right h (by decide : (0 : Int) ≤ maxSlewPpm))
  unfold slewed
  omega

theorem slewed_nonneg {e : Int} (h : 0 ≤ e) : 0 ≤ slewed e := by
  have := slewed_mono h
  simp only [slewed, u64Max] at *
  omega

/-- `at(now)` never increases as `now` does. -/
theorem carried_antitone (c : Carry) {now now' : Int} (h : now ≤ now') :
    carried c now' ≤ carried c now := by
  unfold carried
  cases c.since with
  | none => exact Int.le_refl _
  | some s =>
    have := slewed_mono (e := max 0 (now - s)) (e' := max 0 (now' - s)) (by omega)
    dsimp only
    omega

theorem carried_le {c : Carry} (v : c.Valid) (now : Int) :
    0 ≤ carried c now ∧ carried c now ≤ c.steps := by
  unfold carried Carry.Valid at *
  cases c.since with
  | none => dsimp only; omega
  | some s =>
    have := slewed_nonneg (e := max 0 (now - s)) (by omega)
    dsimp only
    omega

theorem next_zero (c : Carry) (dropped : Bool) (now : Int) :
    next c 0 dropped now =
      if dropped ∧ c.steps ≠ 0 ∧ c.since = none then
        ⟨c.steps, min 255 (c.drops + 1),
          if dropsBeforeDecay ≤ min 255 (c.drops + 1) then some now else none⟩
      else c := by
  obtain ⟨st, d, si⟩ := c
  cases dropped <;> cases si <;> by_cases h : st = 0 <;> simp [next, h]

theorem carried_from (st d now : Int) : carried ⟨st, d, some now⟩ now = max 0 st := by
  simp [carried, slewed, u64Max]
  omega

/-- At the reading that sees it, a step adds to what's carried, saturating at
`u64::MAX`, and a reading with no step leaves it as it is: a drop that starts
the decay takes nothing at once. -/
theorem next_carried {c : Carry} (v : c.Valid) {size : Int} (hs : 0 ≤ size) (dropped : Bool)
    (now : Int) : carried (next c size dropped now) now = min u64Max (carried c now + size) := by
  have hc := carried_le v now
  unfold Carry.Valid u64Max at *
  by_cases hpos : 0 < size
  · simp only [next, hpos, ↓reduceIte, carried]
    rfl
  · have : size = 0 := by omega
    subst this
    rw [next_zero]
    split
    · rename_i h
      have hcs : carried c now = c.steps := by simp only [carried, h.2.2]
      rw [hcs]
      split
      · rw [carried_from]; omega
      · simp only [carried]; omega
    · omega

/-- A reading with no step never raises what's carried at any later time. -/
theorem next_unstepped_le {c : Carry} (v : c.Valid) (dropped : Bool) {now now' : Int}
    (h : now ≤ now') : carried (next c 0 dropped now) now' ≤ carried c now' := by
  rw [next_zero]
  split
  · rename_i hc
    have : carried c now' = c.steps := by simp only [carried, hc.2.2]
    rw [this]
    split
    · have := slewed_nonneg (e := max 0 (now' - now)) (by omega)
      unfold Carry.Valid at v
      simp only [carried]
      omega
    · simp only [carried]; omega
  · exact Int.le_refl _

theorem dropsIn_cons (size : Int) (dropped : Bool) (now : Int) (rest : List (Int × Bool × Int)) :
    dropsIn ((size, dropped, now) :: rest) = (if dropped then 1 else 0) + dropsIn rest := by
  cases dropped <;> simp [dropsIn] <;> omega

theorem held_run {c : Carry} {es : List (Int × Bool × Int)} (hc : c.since = none)
    (h0 : 0 ≤ c.drops) (sizes : ∀ e ∈ es, e.1 = 0) (few : c.drops + dropsIn es < dropsBeforeDecay) :
    (run c es).since = none ∧ (run c es).steps = c.steps := by
  induction es generalizing c with
  | nil => exact ⟨hc, rfl⟩
  | cons e rest ih =>
    obtain ⟨size, dropped, now⟩ := e
    have hz : size = 0 := sizes _ List.mem_cons_self
    subst hz
    have rest0 : ∀ e ∈ rest, e.1 = 0 := fun e he => sizes e (List.mem_cons_of_mem _ he)
    have hr : 0 ≤ dropsIn rest := Int.natCast_nonneg _
    rw [dropsIn_cons] at few
    simp only [run]
    rw [next_zero]
    split
    · rename_i hn
      simp only [hn.1, ↓reduceIte] at few
      have h2 : dropsBeforeDecay = 2 := rfl
      have : ¬ dropsBeforeDecay ≤ min 255 (c.drops + 1) := by omega
      simp only [this, ↓reduceIte]
      exact ih rfl (by dsimp only; omega) rest0 (by dsimp only; omega)
    · exact ih hc h0 rest0 (by split at few <;> omega)

/-- A step isn't forgotten before the kernel's bound drops twice: after it,
through any readings with no step and fewer than two drops, what's carried
is the step added to what was carried before, at every time. -/
theorem held {c : Carry} {size : Int} (hs : 0 < size) (dropped : Bool) (now : Int)
    {es : List (Int × Bool × Int)} (sizes : ∀ e ∈ es, e.1 = 0) (few : dropsIn es < dropsBeforeDecay)
    (now' : Int) :
    carried (run (next c size dropped now) es) now' = min u64Max (carried c now + size) := by
  have hn : next c size dropped now = ⟨min u64Max (carried c now + size), 0, none⟩ := by
    simp only [next, hs, ↓reduceIte]
  obtain ⟨hsince, hsteps⟩ := held_run (c := next c size dropped now) (es := es)
    (by rw [hn]) (by rw [hn]; exact Int.le_refl 0) sizes (by rw [hn]; dsimp only; omega)
  have : carried (run (next c size dropped now) es) now' =
      (run (next c size dropped now) es).steps := by
    simp only [carried, hsince]
  rw [this, hsteps, hn]

/-- The second drop starts the decay, at the slew rate from what was held. -/
theorem second_drop_decays {c : Carry} (v : c.Valid) {size : Int} (hs : 0 < size) (dropped : Bool)
    {now n₁ n₂ : Int} (now' : Int) :
    let held := min u64Max (carried c now + size)
    run (next c size dropped now) [(0, true, n₁), (0, true, n₂)] = ⟨held, 2, some n₂⟩ ∧
      carried (run (next c size dropped now) [(0, true, n₁), (0, true, n₂)]) now' =
        max 0 (held - slewed (max 0 (now' - n₂))) := by
  have := carried_le v now
  have pos : min u64Max (carried c now + size) ≠ 0 := by unfold u64Max; omega
  have hn : next c size dropped now = ⟨min u64Max (carried c now + size), 0, none⟩ := by
    simp only [next, hs, ↓reduceIte]
  generalize min u64Max (carried c now + size) = H at *
  refine ⟨?_, ?_⟩ <;> simp only [run, hn, next_zero, ne_eq, pos, not_false_eq_true, and_self,
    ↓reduceIte, dropsBeforeDecay, carried] <;> rfl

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
def widen (c : Carry) (j s : Int) (dropped : Bool) (now : Int) : Option Int :=
  (step j s 0).map fun _ => min u64Max (carried (next c (stepped j s) dropped now) now + s)

/-- A6, E20: a reading's widening covers both its own jump and every step
still carried. A reading that doesn't fault has a widening within `MAX_BOUND`,
since `assess` faults past it. -/
theorem widen_covers {c : Carry} (v : c.Valid) {j s w : Int} (hs : 0 ≤ s ∧ s ≤ u64Max)
    (dropped : Bool) (now : Int) (h : widen c j s dropped now = some w) (cap : w ≤ Now.maxBound) :
    max j (-j) ≤ w ∧ carried c now ≤ w := by
  simp only [widen, Option.map_eq_some_iff] at h
  obtain ⟨wd, hst, rfl⟩ := h
  rw [next_carried v (stepped_nonneg j s)] at cap ⊢
  have := carried_le v now
  have hwd := widen_eq hs.1 (by rw [Int.min_eq_right hs.2]; exact hst)
  have := step_some hst
  unfold Carry.Valid at v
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
