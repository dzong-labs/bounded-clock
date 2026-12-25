import BoundedClock.Carry
import BoundedClock.CrossCheck

/-!
# The bracket on Linux

G1 and G2 for `LinuxClock`, from the moments it reads and the kernel's bound
to the reading it serves through its floor, over any run of readings,
cross-check widenings and refreshes, a refresh releasing the carry where
`settle` does. A reading is two steps, as a cross-checked one is in the code:
it samples the reference, the monotonic clock and the kernel, and later reads
its moment, with any refreshes between, and widens by how far the system
clock may have slewed since the sample.

A suspend adds to the system clock what the kernel estimates was slept, which
nothing bounds. `Suspends` is the time suspended as it actually changes, and no
reading is served whose estimate rests on a sample from before a change
(`served_awake`). So A12 is asked only of readings with no suspend since the
samples they rest on.

chrony is modelled as what `settle`'s rule needs of it: the samples it holds,
those its latest estimate rests on, and the mark of its latest update, each
at a monotonic instant, and the steps it has made itself. `refresh_keeps`
derives from the rule that once a carry is released, chrony's estimate rests
only on samples measured since the step it carried.
-/

namespace BoundedClock.Linux

open Sample Carry Guarantees

/-- A sample: when its reports date it, when the earliest measurement in it
was taken, and `d`, how far the system clock then stood ahead of the monotonic
clock, less the steps chrony had made by then. -/
structure Measured where
  dated : Int
  taken : Int
  d : Int
  deriving DecidableEq

/-- chrony, at each monotonic instant: every sample of every source, those
its latest estimate rests on, the mark `tracking` shows of its latest
reference update, and the sum of the steps it has made itself. -/
structure Chrony where
  held : Int → List Measured
  basis : Int → List Measured
  mark : Int → Int
  synced : Int → Bool
  own : Int → Int

/-- Where chrony has a measurement at `t`: it shifts what it holds by each step
it makes itself. One it failed to shift has its `d` lower by the step. -/
def Chrony.places (c : Chrony) (t : Int) (m : Measured) : Int := m.d + c.own t

/-- Each sample is one measurement, dated when it was taken. #80. -/
def Single (c : Chrony) : Prop := ∀ t, ∀ m ∈ c.held t, m.dated ≤ m.taken

/-- Once every sample chrony holds is dated after `T`, 4 s or more ago, it
takes in none dated at or before `T`. A restart that reloads the samples it
held when it stopped keeps this; one that reloads an older dump need not. #82. -/
def Forward (c : Chrony) : Prop := ∀ s T, T + 4 * second ≤ s → (∀ m ∈ c.held s, T < m.dated) →
  ∀ u, s ≤ u → ∀ m ∈ c.held u, T < m.dated

structure Behaves (c : Chrony) : Prop where
  takes : ∀ s t, s ≤ t → ∀ m ∈ c.basis t,
    m ∈ c.basis s ∨ ∃ u, s ≤ u ∧ u ≤ t ∧ m ∈ c.held u
  /-- Where chrony selects a source, a changed mark is a reference update,
  which made the estimate anew. -/
  marked : ∀ s t, s ≤ t → c.mark s ≠ c.mark t → c.synced t = true → ∀ m ∈ c.basis t,
    ∃ u, s ≤ u ∧ u ≤ t ∧ m ∈ c.held u

/-- The time suspended, `CLOCK_BOOTTIME` less `CLOCK_MONOTONIC`, as the kernel
holds it at each monotonic instant. -/
structure Suspends where
  total : Int → Int
  /-- The longest a moment's reads of the two clocks are held apart. -/
  gap : Int
  mono : ∀ a b, a ≤ b → total a ≤ total b
  /-- Each suspend adds more than that twice over. One that adds less can't be
  told: none that adds nothing is. -/
  long : ∀ a b, a ≤ b → total b = total a ∨ total a + 2 * gap < total b

/-- The earliest and latest instants of a moment's reads. -/
def lo (n : Point) : Int := n.monotonic - half n.uncertainty
def hi (n : Point) : Int := n.monotonic + half n.uncertainty

/-- What the proofs ask of a moment's two values: each errs by no more than
`gap` on the side that could hide a change. `bracket` in `time.rs` gives that,
reading `CLOCK_MONOTONIC` outside `CLOCK_BOOTTIME` on each side. -/
structure Timed (S : Suspends) (n : Point) : Prop where
  most_le : n.atMost ≤ S.total (lo n) + S.gap
  least_ge : S.total (hi n) - S.gap ≤ n.atLeast
  fits : hi n ≤ u64Max

instance (S : Suspends) (n : Point) : Decidable (Timed S n) :=
  decidable_of_iff
    (n.atMost ≤ S.total (lo n) + S.gap ∧ S.total (hi n) - S.gap ≤ n.atLeast ∧ hi n ≤ u64Max)
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

/-- A healthy host never faults: with no suspend from the start of the
reference's moment to the end of the new one, no change is told, however long
either's reads were held apart. -/
theorem never_without_a_suspend {S : Suspends} {r n : Point}
    (rlo : S.total (lo r) ≤ r.atMost) (rhi : r.atLeast ≤ S.total (hi r))
    (nlo : S.total (lo n) ≤ n.atMost) (nhi : n.atLeast ≤ S.total (hi n))
    (ends : hi r ≤ hi n)
    (starts : lo r ≤ lo n) (same : S.total (hi n) = S.total (lo r)) : ¬suspends r n := by
  have := S.mono _ _ starts
  have := S.mono _ _ ends
  unfold suspends
  omega

/-- A `Taken::Moment` as the suspend comparison reads it. -/
def point (m : Taken.Moment) : Point := ⟨m.wall, m.monotonic, m.uncertainty, m.atMost, m.atLeast⟩

/-- On the NTP path too: a sample `Taken::range` reads has no more suspended at
the end of the call's moment than at the start of its own. -/
theorem range_never_across_a_suspend {S : Suspends} {t : Taken.Taken} {m : Taken.Moment}
    {g : Drift.Drifting} {p : Int × Int} (taken : Timed S (point t.moment))
    (now : Timed S (point m)) (order : lo (point t.moment) ≤ hi (point m))
    (read : Taken.range t m g = some p) :
    S.total (hi (point m)) = S.total (lo (point t.moment)) := by
  have still : ¬suspends (point t.moment) (point m) := Taken.range_awake read
  have := taken.most_le
  have := now.least_ge
  have : (point m).atLeast ≤ (point t.moment).atMost := by unfold suspends at still; omega
  have := S.mono _ _ order
  rcases S.long _ _ order with h | h <;> omega

/-- `raw` in `linux.rs`: `assess` and `wall::reading`, over the kernel's bound
`kb` and the widening `x`. -/
def raw (synced : Bool) (kb wall x : Int) : Option Span :=
  if synced then Carry.reading wall (min u64Max (kb + x)) else none

/-- `Sampled::slewed`: an eighth, rounded up, of the monotonic time from `b`, read
before the kernel, to the latest the moment `n` can have read the system
clock. -/
def slewed (b : Int) (n : Point) : Int :=
  (max 0 (n.monotonic + half n.uncertainty - b) + 7) / 8

theorem slewed_nonneg (b : Int) (n : Point) : 0 ≤ slewed b n := by unfold slewed; omega

/-- `Reference::next`, then `Advanced::reading`, with `slewed` in `kb`. -/
def now (t : Reference) (n : Point) (synced : Bool) (kb : Int) : Option Span :=
  (widen t n).bind (raw synced kb n.wall)

theorem now_brackets {w : World} (inv : Invariant w) {n : Point} {d kb : Int} {τ : Nat}
    {synced : Bool} {r : Span} (a6 : Near n d) (later : w.clock.moment.monotonic ≤ n.monotonic)
    (a9 : (τ : Int) ≤ u64Max) (kb0 : 0 ≤ kb) {a lo hi : Int} (mlo : lo ∈ d :: w.past)
    (mhi : hi ∈ d :: w.past) (low : lo ≤ a) (high : a ≤ hi)
    (covered : apart (n.wall - τ) 0 ≤ kb + apart d a)
    (h : now w.clock n synced kb = some r) : r.Brackets τ := by
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
  unfold raw at h
  split at h
  case isFalse => cases h
  have capped := reading_bound h
  have cap : x ≤ Now.maxBound := by
    unfold Now.maxBound u64Max at *
    omega
  have toLo := widen_covers inv a6 later hx cap mlo
  have toHi := widen_covers inv a6 later hx cap mhi
  have held : n.wall - min u64Max (kb + x) ≤ (τ : Int) ∧
      (τ : Int) ≤ n.wall + min u64Max (kb + x) := by
    unfold apart Now.maxBound u64Max at *
    omega
  have := reading_brackets held ⟨Int.natCast_nonneg τ, a9⟩ h
  rwa [Int.toNat_natCast] at this

/-- What happens to the clock. -/
inductive Step where
  /-- A reading copies the reference, reads the monotonic clock, `b`, then
  `adjtimex` at `k`. -/
  | sample (synced : Bool) (kb b k : Int)
  /-- That reading's moment, `d` then, and the instant: the live reference
  takes the moment, and the reading is made from the copy. -/
  | read (n : Point) (d : Int) (p : Nat)
  /-- The cross-check's widening. -/
  | raise (size now : Int)
  /-- `refresh`: the report chrony gave at `shown`, between the monotonic
  clock's `started` and `ended`. -/
  | refresh (r : Report) (started shown ended : Int)
  /-- A refresh that settles nothing, its read having failed or asked only
  `tracking`: it drops the watch. -/
  | drop

/-- What a reading holds from `sample` to `read`. -/
structure Sampled where
  world : World
  forgot : Option Int
  asleep : Int
  synced : Bool
  kb : Int
  b : Int
  k : Int

/-- The clock's state; `forgot`, the latest step of the carry last released;
`asleep`, the end of the moment that told the last suspend, or else the first
moment's start; and the reading under way. -/
structure State where
  world : World
  watch : Option Watch
  forgot : Option Int
  asleep : Int
  held : Option Sampled

/-- A refresh may release, which `Carry.Honest` allows anywhere. -/
def Step.events : Step → List Carry.Event
  | .read n d _ => [.read n d]
  | .raise s t => [.raise s t]
  | .refresh .. => [.release]
  | _ => []

/-- `sees` is what of a report the rule looks at: all of it, `id`, for the
code's. -/
def next (sees : Report → Report) (s : State) : Step → State
  | .sample synced kb b k =>
    { s with held := some ⟨s.world, s.forgot, s.asleep, synced, kb, b, k⟩ }
  | .read n d _ =>
    { s with
      world := s.world.step (.read n d), held := none
      asleep := if suspends s.world.clock.moment n then hi n else s.asleep }
  | .raise a t => { s with world := s.world.step (.raise a t) }
  | .refresh r started _ ended =>
    let out := settle s.world.clock.carry s.watch (sees r) started ended
    if out.1 = s.world.clock.carry then { s with watch := out.2 }
    else ⟨s.world.step .release, out.2, some s.world.clock.carry.since, s.asleep, s.held⟩
  | .drop => { s with watch := none }

def instants : List Step → List Nat
  | [] => []
  | .read _ _ p :: rest => p :: instants rest
  | _ :: rest => instants rest

def Throughout (sees : Report → Report) (P : State → Step → Prop) : State → List Step → Prop
  | _, [] => True
  | s, x :: rest => P s x ∧ Throughout sees P (next sees s x) rest

def start (m : Point) (dm : Int) : State := ⟨prime m dm, none, none, lo m, none⟩

/-- The report facts A12 lists, of the answer on chrony's port. -/
def Reported (c : Chrony) (s : State) : Step → Prop
  | .refresh r _ shown _ =>
    r.update = c.mark shown ∧
      (∀ m ∈ c.held shown, ∃ src ∈ r.sources,
        shown - m.dated < (src.oldest + slackOf s.world.clock.carry + 1) * second) ∧
      (r.synced = true → c.synced shown = true ∧ r.sources ≠ []) ∧ ∀ src ∈ r.sources, 0 ≤ src.oldest
  | _ => True

/-- A12's bound, at a reading the kernel is synchronized for, whose estimate
rests on no sample from before a suspend: at its moment the system clock is off
by no more than the kernel's bound, what it may have slewed since, and how far
it is from where chrony, when the bound was read, had a measurement its estimate
rested on. -/
def A12 (c : Chrony) (τ : Nat → Nat) (S : Suspends) (s : State) : Step → Prop
  | .read n d p =>
    match s.held with
    | some h => h.synced = true → 0 ≤ h.kb ∧
        ((∀ m ∈ c.basis h.k, S.total (hi n) ≤ S.total m.taken) → ∃ m ∈ c.basis h.k,
          apart (n.wall - τ p) 0 ≤ h.kb + slewed h.b n + apart d (c.places h.k m))
    | none => True
  | _ => True

/-- Each moment bounds the time suspended. -/
def Moments (S : Suspends) : Step → Prop
  | .read n _ _ => Timed S n
  | _ => True

def After (forgot : Option Int) (t : Int) : Prop := ∀ f ∈ forgot, f < t

/-- The readings saw what chrony measured: a measurement in the estimate the
kernel's bound was read under, unless older than the step of a carry released
before then, is had by chrony at a `d` among the reference moments' since that
release. E41 and E53 are runs where it isn't. -/
def Seen (c : Chrony) (s : State) : Step → Prop
  | .read _ d _ =>
    match s.held with
    | some h => ∀ m ∈ c.basis h.k, After h.forgot m.taken →
        ∃ lo ∈ d :: h.world.past, ∃ hi ∈ d :: h.world.past,
          lo ≤ c.places h.k m ∧ c.places h.k m ≤ hi
    | none => True
  | _ => True

/-- What the locks give: refreshes run one at a time, and a reading copies the
reference after every refresh that has settled, and reads the kernel after
that. A refresh that settles later is under no order with it. -/
def Ordered : Int → List Step → Prop
  | _, [] => True
  | g, .sample _ _ _ k :: rest => g ≤ k ∧ Ordered g rest
  | g, .refresh _ started shown ended :: rest =>
    g ≤ started ∧ started ≤ shown ∧ shown ≤ ended ∧ Ordered ended rest
  | g, _ :: rest => Ordered g rest

/-- What the reference and carry remember of the last suspend seen, `asleep`:
its least bound is from no later, and since then it is the first moment, a
carry past any bound still holds it, or every sample in the estimate at `when'`
was taken with that much suspended. -/
structure Woke (c : Chrony) (S : Suspends) (first : Int) (clock : Reference) (asleep : Int)
    (when' : Int → Prop) : Prop where
  base : clock.moment.atMost ≤ S.total asleep + S.gap
  since : asleep = first ∨
    (asleep ≤ clock.carry.since ∧ Now.maxBound < clock.carry.steps) ∨
    ∀ t, when' t → ∀ m ∈ c.basis t, S.total asleep ≤ S.total m.taken

theorem Woke.weaken {c : Chrony} {S : Suspends} {first asleep : Int} {clock : Reference}
    {p q : Int → Prop} (w : Woke c S first clock asleep p) (h : ∀ t, q t → p t) :
    Woke c S first clock asleep q :=
  ⟨w.base, w.since.imp id (Or.imp id fun all t ht => all t (h t ht))⟩

theorem woke_next {c : Chrony} {S : Suspends} {first asleep s t : Int} {clock : Reference}
    {when' : Int → Prop} (w : Woke c S first clock asleep when') (v : clock.carry.Valid) :
    Woke c S first { clock with carry := Carry.next clock.carry s t } asleep when' := by
  refine ⟨w.base, ?_⟩
  rcases w.since with h | ⟨h1, h2⟩ | h
  · exact .inl h
  · refine .inr (.inl ?_)
    unfold Carry.Valid at v
    unfold Carry.next
    split
    · unfold Now.maxBound u64Max at *
      dsimp only
      omega
    · exact ⟨h1, h2⟩
  · exact .inr (.inr h)

theorem woke_read {c : Chrony} {S : Suspends} {first asleep : Int} {w : World}
    {when' : Int → Prop} (inv : Invariant w) (woke : Woke c S first w.clock asleep when')
    {n : Point} {d : Int} (near : Near n d) (timed : Timed S n) :
    Woke c S first (w.step (.read n d)).clock
      (if suspends w.clock.moment n then hi n else asleep) when' := by
  rw [step_read_clock]
  have v := inv.valid
  have hn : 0 ≤ n.uncertainty := near.1
  split
  · rename_i h
    have replaces : replaced w.clock.moment n := Or.inl h
    have ends : lo n ≤ hi n := by unfold lo hi half; omega
    have mono := S.mono _ _ ends
    refine ⟨?_, .inr (.inl ?_)⟩
    · have moved : (advance w.clock n).moment = n := by
        unfold advance keptMoment
        dsimp only
        rw [ite_eq_left h, ite_eq_left replaces]
      rw [moved]
      have := timed.most_le
      omega
    · have sized : size w.clock.moment n = reach w.clock.moment n := ite_eq_left replaces
      have paid : penalty w.clock.moment n = Now.maxBound + 1 := ite_eq_left h
      have dated : since w.clock.moment n = hi n := by
        have := timed.fits
        unfold since
        rw [ite_eq_left h]
        unfold hi at *
        omega
      have past : Now.maxBound < reach w.clock.moment n := by
        have := fuzz_nonneg inv.near.1 hn
        unfold reach Now.maxBound u64Max at *
        omega
      have pos : 0 < size w.clock.moment n := by
        unfold Now.maxBound at past
        omega
      unfold advance Carry.next
      dsimp only
      rw [ite_eq_left pos]
      unfold Carry.Valid at v
      rw [sized, dated]
      unfold Now.maxBound u64Max at *
      dsimp only
      omega
  · rename_i h
    have carried := woke_next (s := size w.clock.moment n) (t := since w.clock.moment n) woke v
    refine ⟨?_, carried.since⟩
    have low : (advance w.clock n).moment.atMost ≤ w.clock.moment.atMost := by
      unfold advance keptMoment
      dsimp only
      rw [ite_eq_right h]
      dsimp only
      omega
    exact Int.le_trans low woke.base

/-- No reading is served across a suspend: one `Reference::next` and
`wall::reading` can serve has no more suspended at the end of its moment than
when any sample its estimate rests on was taken. -/
theorem served_awake {c : Chrony} {S : Suspends} {first asleep k : Int} {clock : Reference}
    (woke : Woke c S first clock asleep (· = k)) (awoke : ∀ m ∈ c.basis k,
      S.total first ≤ S.total m.taken) {n : Point} (timed : Timed S n)
    (still : ¬suspends clock.moment n) (small : clock.carry.steps ≤ Now.maxBound) :
    ∀ m ∈ c.basis k, S.total (hi n) ≤ S.total m.taken := by
  intro m hm
  have same : S.total (hi n) ≤ S.total asleep := by
    have := woke.base
    have := timed.least_ge
    have : n.atLeast ≤ clock.moment.atMost := by unfold suspends at still; omega
    by_cases order : asleep ≤ hi n
    · rcases S.long _ _ order with h | h <;> omega
    · exact S.mono _ _ (by omega)
  rcases woke.since with h | ⟨_, h⟩ | h
  · rw [h] at same
    exact Int.le_trans same (awoke m hm)
  · omega
  · exact Int.le_trans same (h k rfl m hm)

/-- What holds from the instant `g` on. -/
structure Kept (c : Chrony) (S : Suspends) (first : Int) (s : State) (g : Int) : Prop where
  woke : Woke c S first s.world.clock s.asleep (g ≤ ·)
  basis : ∀ t, g ≤ t → ∀ m ∈ c.basis t, After s.forgot m.taken
  watch : ∀ w, s.watch = some w → ∃ t₀, t₀ ≤ g ∧ c.mark t₀ = w.update ∧
    ∀ u, t₀ ≤ u → ∀ m ∈ c.held u, w.since < m.taken

theorem postdated_holds {c : Chrony} (forward : Forward c) (single : Single c) {carry : Carry}
    (v : carry.Valid) (stepped : carry.steps ≠ 0) {r : Report} {started shown : Int}
    (le : started ≤ shown)
    (listed : ∀ m ∈ c.held shown, ∃ src ∈ r.sources,
      shown - m.dated < (src.oldest + slackOf carry + 1) * second)
    (some' : r.synced = true → r.sources ≠ []) (ages : ∀ src ∈ r.sources, 0 ≤ src.oldest)
    (h : postdated r (slackOf carry) (age carry started) = true) :
    ∀ u, shown ≤ u → ∀ m ∈ c.held u, carry.since < m.taken := by
  intro u hu m hm
  obtain ⟨synced, all⟩ := postdated_true h
  have slack : 3 ≤ slackOf carry := by
    unfold Carry.Valid at v
    unfold slackOf slackSeconds u64Max second at *
    omega
  have old : carry.since + 4 * second ≤ started := by
    obtain ⟨src, mem⟩ := List.exists_mem_of_ne_nil _ (some' synced)
    have := all src mem
    have := ages src mem
    unfold age second at *
    omega
  have here : ∀ m ∈ c.held shown, carry.since < m.dated := by
    intro m hm
    obtain ⟨src, mem, short⟩ := listed m hm
    have := all src mem
    unfold age second at *
    omega
  have := forward shown carry.since (by omega) here u hu m hm
  have := single u m hm
  omega

theorem refresh_keeps {c : Chrony} (behaves : Behaves c) (forward : Forward c)
    (single : Single c) {S : Suspends} {first : Int} {s : State}
    (v : s.world.clock.carry.Valid)
    {g started shown ended : Int} {r : Report} (ge : g ≤ started) (le : started ≤ shown)
    (fin : shown ≤ ended) (kept : Kept c S first s g)
    (reported : Reported c s (.refresh r started shown ended)) :
    Kept c S first (next id s (.refresh r started shown ended)) ended := by
  obtain ⟨mark, listed, some', ages⟩ := reported
  unfold next
  simp only [id]
  have watch : ∀ w', (settle s.world.clock.carry s.watch r started ended).2 = some w' →
      ∃ t₀, t₀ ≤ ended ∧ c.mark t₀ = w'.update ∧
        ∀ u, t₀ ≤ u → ∀ m ∈ c.held u, w'.since < m.taken := by
    intro w' h
    rcases settle_watch h with ⟨w₀, had, rfl, _, _⟩ | ⟨rfl, fresh⟩
    · obtain ⟨t₀, early, marked, holds⟩ := kept.watch w₀ had
      exact ⟨t₀, by omega, marked, holds⟩
    · have stepped : s.world.clock.carry.steps ≠ 0 := fun none' => by simp [settle, none'] at h
      exact ⟨shown, fin, mark.symm,
        postdated_holds forward single v stepped le listed (fun h => (some' h).2) ages fresh⟩
  have still : Woke c S first s.world.clock s.asleep (ended ≤ ·) :=
    kept.woke.weaken fun t ht => by omega
  split
  · exact ⟨still, fun t ht => kept.basis t (by omega), watch⟩
  · rename_i released
    obtain ⟨_, synced, _, w₀, had, since, _, changed, _⟩ :=
      settle_releases_only_when_measured released
    obtain ⟨t₀, early, marked, holds⟩ := kept.watch w₀ had
    rw [since] at holds
    have differs : c.mark t₀ ≠ c.mark shown := by rw [marked, ← mark]; exact changed
    have basis : ∀ m ∈ c.basis shown, s.world.clock.carry.since < m.taken := by
      intro m hm
      obtain ⟨u, after, _, inU⟩ := behaves.marked t₀ shown (by omega) differs (some' synced).1 m hm
      exact holds u after m inU
    have later : ∀ t, ended ≤ t → ∀ m ∈ c.basis t, s.world.clock.carry.since < m.taken := by
      intro t ht m hm
      rcases behaves.takes shown t (by omega) m hm with old | ⟨u, after, _, inU⟩
      · exact basis m old
      · exact holds u (by omega) m inU
    refine ⟨⟨still.base, ?_⟩, fun t ht m hm f hf => ?_, watch⟩
    · rcases still.since with h | ⟨h, _⟩ | h
      · exact .inl h
      · refine .inr (.inr fun t ht m hm => S.mono s.asleep m.taken ?_)
        exact Int.le_of_lt (Int.lt_of_le_of_lt h (later t ht m hm))
      · exact .inr (.inr h)
    · cases hf
      exact later t ht m hm

structure Grounds (sees : Report → Report) (c : Chrony) (τ : Nat → Nat) (S : Suspends)
    (m : Point) (dm : Int) (steps : List Step) : Prop where
  a1 : Steady τ
  a6 : Near m dm ∧ Carry.Honest m.monotonic (steps.flatMap Step.events)
  a9 : ∀ p ∈ instants steps, (τ p : Int) ≤ u64Max
  behaves : Behaves c
  reported : Throughout sees (Reported c) (start m dm) steps
  a12 : Throughout sees (A12 c τ S) (start m dm) steps
  timed : Timed S m ∧ Throughout sees (fun _ => Moments S) (start m dm) steps
  /-- The locks order the run; the code's, not an assumption. -/
  ordered : Ordered m.monotonic steps
  locked : (instants steps).Pairwise (· ≤ ·)

structure Assumed (sees : Report → Report) (c : Chrony) (τ : Nat → Nat) (S : Suspends)
    (m : Point) (dm : Int) (steps : List Step) : Prop extends Grounds sees c τ S m dm steps where
  forward : Forward c
  single : Single c
  seen : Throughout sees (Seen c) (start m dm) steps
  /-- chrony has measured since any suspend before the clock was built. -/
  awoke : ∀ t, ∀ s ∈ c.basis t, S.total (lo m) ≤ S.total s.taken

theorem next_invariant {sees : Report → Report} {s : State} (inv : Invariant s.world) {x : Step}
    {rest : List Step}
    (a6 : Carry.Honest s.world.clock.moment.monotonic ((x :: rest).flatMap Step.events)) :
    Invariant (next sees s x).world ∧
      Carry.Honest (next sees s x).world.clock.moment.monotonic (rest.flatMap Step.events) ∧
      s.world.clock.moment.monotonic ≤ (next sees s x).world.clock.moment.monotonic := by
  rw [List.flatMap_cons] at a6
  cases x with
  | sample synced kb b k => exact ⟨inv, a6, Int.le_refl _⟩
  | drop => exact ⟨inv, a6, Int.le_refl _⟩
  | raise a t => exact ⟨step_invariant inv a6, step_honest a6, Int.le_refl _⟩
  | read n d p =>
    refine ⟨step_invariant inv a6, step_honest a6, ?_⟩
    have later := a6.2.1
    have moved : (advance s.world.clock n).moment.monotonic =
        (if replaced s.world.clock.moment n then n else s.world.clock.moment).monotonic :=
      kept_monotonic _ _
    change _ ≤ (s.world.step (.read n d)).clock.moment.monotonic
    rw [step_read_clock, moved]
    split <;> omega
  | refresh r a b e =>
    unfold next
    dsimp only
    split
    · exact ⟨inv, a6, Int.le_refl _⟩
    · exact ⟨step_invariant (e := .release) inv a6, step_honest (e := .release) a6,
        Int.le_refl _⟩

/-- What a sample keeps, whatever settles before its moment. -/
structure Good (c : Chrony) (S : Suspends) (first : Int) (s : State) (h : Sampled) : Prop where
  woke : Woke c S first h.world.clock h.asleep (· = h.k)
  inv : Invariant h.world
  earlier : h.world.clock.moment.monotonic ≤ s.world.clock.moment.monotonic
  basis : ∀ m ∈ c.basis h.k, After h.forgot m.taken

theorem reading_brackets_at {c : Chrony} {τ : Nat → Nat} {S : Suspends} {first : Int}
    {s : State} {h : Sampled} (awoke : ∀ t, ∀ s ∈ c.basis t, S.total first ≤ S.total s.taken)
    (good : Good c S first s h) (held : s.held = some h) {n : Point} {d : Int} {p : Nat}
    (timed : Timed S n)
    (near : Near n d) (later : s.world.clock.moment.monotonic ≤ n.monotonic)
    (a9 : (τ p : Int) ≤ u64Max) (a12 : A12 c τ S s (.read n d p)) (seen : Seen c s (.read n d p))
    {r : Span} (served : now h.world.clock n h.synced (h.kb + slewed h.b n) = some r) :
    r.Brackets (τ p) := by
  have sync : h.synced = true := by
    obtain ⟨_, _, served⟩ := Option.bind_eq_some_iff.mp served
    unfold raw at served
    split at served
    · assumption
    · cases served
  simp only [A12, held] at a12
  simp only [Seen, held] at seen
  obtain ⟨kb0, a12⟩ := a12 sync
  have awake : ∀ m ∈ c.basis h.k, S.total (hi n) ≤ S.total m.taken := by
    obtain ⟨x, hx, hraw⟩ := Option.bind_eq_some_iff.mp served
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hx
    have capped : min u64Max (h.kb + slewed h.b n + min u64Max
        (carried h.world.clock.carry + reach h.world.clock.moment n)) ≤ Now.maxBound := by
      unfold raw at hraw
      rw [ite_eq_left sync] at hraw
      exact reading_bound hraw
    have := slewed_nonneg h.b n
    obtain ⟨still, small⟩ := Carry.served (t := h.world.clock) (n := n)
      (by have v := good.inv.valid; unfold Carry.Valid at v; exact v.1) good.inv.near.1 near.1
      (by unfold Now.maxBound u64Max at *; omega)
    exact served_awake good.woke (awoke h.k) timed still small
  obtain ⟨m, mem, covered⟩ := a12 awake
  obtain ⟨lo, mlo, hi, mhi, low, high⟩ := seen m mem (good.basis m mem)
  exact now_brackets good.inv near (Int.le_trans good.earlier later) a9
    (Int.add_nonneg kb0 (slewed_nonneg h.b n)) mlo mhi low high covered served

def reads {F : Type} (sees : Report → Report) (fault : F) (reference : Nat → Except F Span) :
    State → List Step → List (CrossCheck.Read F)
  | _, [] => []
  | s, .read n d p :: rest =>
    match s.held with
    | some h =>
      ⟨(now h.world.clock n h.synced (h.kb + slewed h.b n)).elim (.error fault) .ok,
          reference p, p⟩ ::
        reads sees fault reference (next sees s (.read n d p)) rest
    | none => reads sees fault reference (next sees s (.read n d p)) rest
  | s, x :: rest => reads sees fault reference (next sees s x) rest

/-- The raw readings the floor is given. A faulted reading still moves the
reference. -/
def events (sees : Report → Report) (s : State) (steps : List Step) : List Floor.Event :=
  CrossCheck.events (reads sees () (fun _ => .error ()) s steps)

theorem start_kept {c : Chrony} {S : Suspends} {m : Point} {dm g : Int} (timed : Timed S m) :
    Kept c S (lo m) (start m dm) g :=
  ⟨⟨timed.most_le, .inl rfl⟩, fun _ _ _ _ _ h => (by cases h), fun _ h => (by cases h)⟩

theorem reads_held {F : Type} {fault : F} {reference : Nat → Except F Span} {c : Chrony}
    (behaves : Behaves c) (forward : Forward c)
    (single : Single c) {τ : Nat → Nat} (a1 : Steady τ) {S : Suspends} {first : Int}
    (awoke : ∀ t, ∀ s ∈ c.basis t, S.total first ≤ S.total s.taken) {s : State}
    (inv : Invariant s.world) {steps : List Step} {g : Int} {last : Nat}
    (kept : Kept c S first s g) (good : ∀ h, s.held = some h → Good c S first s h)
    (timed : Throughout id (fun _ => Moments S) s steps)
    (a6 : Carry.Honest s.world.clock.moment.monotonic (steps.flatMap Step.events))
    (a9 : ∀ p ∈ instants steps, (τ p : Int) ≤ u64Max)
    (reported : Throughout id (Reported c) s steps) (a12 : Throughout id (A12 c τ S) s steps)
    (seen : Throughout id (Seen c) s steps) (ordered : Ordered g steps)
    (locked : (instants steps).Pairwise (· ≤ ·)) (from' : ∀ p ∈ instants steps, last ≤ τ p)
    (ntp : ∀ p ∈ instants steps, ∀ v, reference p = .ok v → v.Brackets (τ p)) :
    CrossCheck.Held τ last (reads id fault reference s steps) := by
  induction steps generalizing s g last with
  | nil => trivial
  | cons x rest ih =>
    obtain ⟨inv', a6', moved⟩ := next_invariant (sees := id) inv a6
    have still : ∀ h, s.held = some h → Good c S first (next id s x) h :=
      fun h had => let old := good h had
        ⟨old.woke, old.inv, Int.le_trans old.earlier moved, old.basis⟩
    cases x with
    | sample synced kb b k =>
      obtain ⟨ge, ordered⟩ := ordered
      have good' : ∀ h, (next id s (.sample synced kb b k)).held = some h →
          Good c S first (next id s (.sample synced kb b k)) h := by
        intro h hh
        cases hh
        exact ⟨kept.woke.weaken fun t ht => ht ▸ ge, inv, Int.le_refl _, kept.basis k ge⟩
      exact ih inv' ⟨kept.woke, kept.basis, kept.watch⟩ good' timed.2 a6' a9 reported.2 a12.2 seen.2
        ordered locked from' ntp
    | read n d p =>
      obtain ⟨near, later, _⟩ := a6
      obtain ⟨first, locked⟩ := List.pairwise_cons.mp locked
      have woke' := woke_read (d := d) inv kept.woke near timed.1
      have tail := ih inv' (last := τ p) ⟨woke', kept.basis, kept.watch⟩ (fun _ h => by cases h)
        timed.2 a6' (fun q hq => a9 q (List.mem_cons_of_mem _ hq)) reported.2 a12.2 seen.2 ordered locked
        (fun q hq => a1 p q (first q hq)) fun q hq => ntp q (List.mem_cons_of_mem _ hq)
      unfold reads
      split
      · rename_i h held
        refine ⟨fun r hr => ?_, ntp p List.mem_cons_self, from' p List.mem_cons_self, tail⟩
        dsimp only at hr
        cases served : now h.world.clock n h.synced (h.kb + slewed h.b n) with
        | none => rw [served] at hr; cases hr
        | some r' =>
          rw [served] at hr
          cases hr
          exact reading_brackets_at awoke (good h held) held timed.1 near later
            (a9 p List.mem_cons_self) a12.1 seen.1 served
      · exact CrossCheck.held_earlier (from' p List.mem_cons_self) tail
    | raise a t =>
      exact ih inv' ⟨woke_next kept.woke inv.valid, kept.basis, kept.watch⟩ still timed.2 a6' a9
        reported.2 a12.2 seen.2 ordered locked from' ntp
    | drop =>
      exact ih inv' ⟨kept.woke, kept.basis, fun _ h => by cases h⟩ still timed.2 a6' a9
        reported.2 a12.2 seen.2 ordered locked from' ntp
    | refresh r a b e =>
      obtain ⟨ge, le, fin, ordered⟩ := ordered
      have same : (next id s (.refresh r a b e)).held = s.held := by
        unfold next
        dsimp only
        split <;> rfl
      exact ih inv' (refresh_keeps behaves forward single inv.valid ge le fin kept reported.1)
        (fun h hh => still h (same ▸ hh)) timed.2 a6' a9 reported.2 a12.2 seen.2 ordered locked from' ntp

/-- G1 and G2 for `CrossCheckClock`, from both clocks' assumptions: a run of
its `LinuxClock`, and `NtpClock` readings that bracket actual time at the
moment both are read, as `Now.now_brackets_measured` gives. -/
theorem cross_checked {F : Type} {fault : F} {reference : Nat → Except F Span} {c : Chrony}
    {τ : Nat → Nat} {S : Suspends} {m : Point} {dm : Int} {steps : List Step}
    (h : Assumed id c τ S m dm steps)
    (ntp : ∀ p ∈ instants steps, ∀ v, reference p = .ok v → v.Brackets (τ p)) :
    Meets τ (Floor.clockOf (CrossCheck.events (reads id fault reference (start m dm) steps))) :=
  Floor.honest_meets <| CrossCheck.events_honest <|
    reads_held h.behaves h.forward h.single h.a1 h.awoke (prime_invariant h.a6.1)
      (start_kept h.timed.1) (fun _ h => by cases h) h.timed.2 h.a6.2 h.a9
      h.reported h.a12 h.seen h.ordered h.locked (fun _ _ => Nat.zero_le _) ntp

/-- G1 and G2, end to end, for `LinuxClock`: every reading it serves is well
formed and brackets actual time at an instant during the call. -/
theorem bracketed {c : Chrony} {τ : Nat → Nat} {S : Suspends} {m : Point} {dm : Int}
    {steps : List Step} (h : Assumed id c τ S m dm steps) : Meets τ (Floor.clockOf (events id (start m dm) steps)) :=
  cross_checked (fault := ()) (reference := fun _ => .error ()) h fun _ _ _ h => nomatch h

instance (c : Chrony) (τ : Nat → Nat) (S : Suspends) (s : State) (x : Step) :
    Decidable (A12 c τ S s x) := by
  obtain ⟨_, _, _, _, held⟩ := s
  cases held <;> cases x <;> dsimp only [A12] <;> infer_instance

instance (forgot : Option Int) (t : Int) : Decidable (After forgot t) := by
  unfold After; infer_instance

instance (c : Chrony) (s : State) (x : Step) : Decidable (Seen c s x) := by
  obtain ⟨_, _, _, _, held⟩ := s
  cases held <;> cases x <;> dsimp only [Seen] <;> infer_instance

instance (S : Suspends) (x : Step) : Decidable (Moments S x) := by
  cases x <;> unfold Moments <;> infer_instance

instance (c : Chrony) (s : State) (x : Step) : Decidable (Reported c s x) := by
  cases x <;> unfold Reported <;> infer_instance

private def base : Int := 100 * second
private def τ (p : Nat) : Nat := 100000000000 + p
private def primed : Point := ⟨base, 0, 100, 0, 0⟩
private def before : Point := ⟨base + second, second, 100, 0, 0⟩
private def stepped : Point := ⟨base + 10 * second + 5 * ms, 10 * second, 100, 0, 0⟩
private def settled : Point := ⟨base + 40 * second, 40 * second - 5 * ms, 100, 0, 0⟩
private def unslewed : Point := ⟨base + 40 * second + 5 * ms, 40 * second, 100, 0, 0⟩

private def old : Measured := ⟨0, 0, base⟩
private def new : Measured := ⟨20 * second, 20 * second, base + 5 * ms⟩
/-- #80: dated after the step, with a measurement from before it in it. -/
private def blend : Measured := ⟨20 * second, 0, base⟩

private def stepless : Point := ⟨base + 10 * second, 10 * second, 100, 0, 0⟩

private def up : Int := 30 * second + 500 * ms

/-- chrony holds `old`, then `mid` from 20 s and `last` from 35 s, and its
updates at `up` and 36 s take the estimate to each. -/
private def chrony (mid last : List Measured) : Chrony where
  held t := if t < 20 * second then [old] else if t < 35 * second then mid else last
  basis t := if t < up then [old] else if t < 36 * second then mid else last
  mark t := if t < up then 100 else if t < 36 * second then 101 else 102
  synced _ := true
  own _ := 0

private theorem behaves (mid last : List Measured) : Behaves (chrony mid last) := by
  have hs : second = 1000000000 := rfl
  have hu : up = 30500000000 := by decide
  have fresh : ∀ s t, s ≤ t → (chrony mid last).mark s ≠ (chrony mid last).mark t →
      ∀ m ∈ (chrony mid last).basis t, ∃ u, s ≤ u ∧ u ≤ t ∧ m ∈ (chrony mid last).held u := by
    intro s t st ne m h
    simp only [chrony] at ne h ⊢
    by_cases a : t < up
    · simp [a, show s < up by omega] at ne
    · by_cases b : t < 36 * second
      · by_cases d : s < up
        · refine ⟨up, by omega, by omega, ?_⟩
          simpa [a, b, show ¬up < 20 * second by omega, show up < 35 * second by omega] using h
        · simp [a, b, d, show s < 36 * second by omega] at ne
      · refine ⟨t, st, Int.le_refl t, ?_⟩
        simpa [a, b, show ¬t < 20 * second by omega, show ¬t < 35 * second by omega] using h
  refine ⟨fun s t st m h => ?_, fun s t st ne _ => fresh s t st ne⟩
  by_cases same : (chrony mid last).mark s = (chrony mid last).mark t
  · left
    simp only [chrony] at same h ⊢
    by_cases a : s < up <;> by_cases b : t < up <;> by_cases c : s < 36 * second <;>
      by_cases d : t < 36 * second <;> simp only [a, b, c, d, ↓reduceIte] at same h ⊢ <;>
      first | exact h | omega
  · exact .inr (fresh s t st same m h)

private theorem forward {mid : List Measured}
    (arrive : ∀ m ∈ mid, m = old ∨ 16 * second ≤ m.dated) : Forward (chrony mid mid) := by
  intro s T late all u su m h
  simp only [chrony, ite_self] at h all
  by_cases a : s < 20 * second
  · simp only [a, ↓reduceIte, List.mem_singleton, forall_eq] at all
    split at h
    · cases List.mem_singleton.mp h; exact all
    · rcases arrive m h with rfl | _
      · exact all
      · omega
  · simp only [a, show ¬u < 20 * second by omega, ↓reduceIte] at all h
    exact all m h

private theorem single {mid last : List Measured} (a : ∀ m ∈ mid, m.dated ≤ m.taken)
    (b : ∀ m ∈ last, m.dated ≤ m.taken) : Single (chrony mid last) := by
  intro t m h
  simp only [chrony] at h
  repeat' split at h
  · cases List.mem_singleton.mp h; decide
  · exact a m h
  · exact b m h

private theorem steady : Steady τ := fun _ _ h => by unfold τ; omega

/-- A host that never suspends. -/
private def awake : Suspends :=
  ⟨fun _ => 0, 0, fun _ _ _ => Int.le_refl _, fun _ _ _ => .inl rfl⟩

/-- A run up to a reading at `last`, each reading's moment 1 µs after its
sample: the system clock is stepped 5 ms ahead,
a reading carries it, and two refreshes see reports of `first` and then
`second'`. -/
private def run (first second' : List Source) (last : Point) : List Step :=
  [.sample true 300000 (second - 1000) second, .read before base 1000000000,
    .sample true 300000 (10 * second - 1000) (10 * second),
    .read stepped (base + 5 * ms) 10000000000,
    .refresh ⟨100, true, first⟩ (30 * second) (30 * second) (30 * second),
    .refresh ⟨101, true, second'⟩ (31 * second) (31 * second) (31 * second),
    .sample true 300000 (last.monotonic - 1000) (39 * second),
    .read last (base + 5 * ms) 40000000000]

private theorem grounds (sees : Report → Report) (c : Chrony) (a b : List Source) {last : Point}
    (near : Near last (base + 5 * ms)) (later : stepped.monotonic ≤ last.monotonic)
    (behaves : Behaves c) (reported : Throughout sees (Reported c) (start primed base) (run a b last))
    (a12 : Throughout sees (A12 c τ awake) (start primed base) (run a b last))
    (timed : Throughout sees (fun _ => Moments awake) (start primed base) (run a b last)) :
    Grounds sees c τ awake primed base (run a b last) := by
  refine ⟨steady, ⟨by decide, ?_⟩, by simp only [run, instants]; decide, behaves, reported, a12,
    ⟨by decide, timed⟩, ?_, by simp only [run, instants]; decide⟩
  · simp only [run, List.flatMap_cons, List.flatMap_nil, Step.events, List.cons_append,
      List.nil_append, Carry.Honest]
    exact ⟨by decide, by decide, by decide, by decide, near, later, trivial⟩
  · simp only [run, Ordered]
    decide

private def one : List Source := [⟨1, 10⟩]
private def one' : List Source := [⟨1, 11⟩]
private def two : List Source := [⟨1, 10⟩, ⟨2, 30⟩]
private def two' : List Source := [⟨1, 11⟩, ⟨2, 31⟩]

/-- A run that meets every hypothesis. The step is carried; chrony measures
it, prunes what it took before, and slews it out; `settle` releases the carry
on the second report; and every reading, before and after, brackets actual
time. -/
theorem a_run_that_meets_every_hypothesis :
    let c := chrony [new] [new]
    Assumed id c τ awake primed base (run one one' settled) ∧
      events id (start primed base) (run one one' settled) =
        [.read ⟨100999699768, 101000300232⟩ 1000000000,
          .read ⟨109999699768, 110010300232⟩ 10000000000,
          .read ⟨139999699768, 140000300232⟩ 40000000000] := by
  refine ⟨⟨grounds _ _ _ _ (by decide) (by decide)
    (behaves _ _) ?_ ?_ ?_, forward (by decide), single (by decide) (by decide),
    ?_, fun _ _ _ => Int.le_refl _⟩, by decide⟩ <;> simp only [run, Throughout] <;> decide

/-- What `settle` looked at before it required every source with samples:
those it could reach. Source 2 it could not. -/
private def reachable (r : Report) : Report :=
  { r with sources := r.sources.filter fun s => s.address != 2 }

/-- That rule misses. Source 2, offline, holds a sample from before the step,
and chrony's update still rests on it. The rule releases the carry, every
hypothesis holds, and the last reading ends 4.7 ms past actual time. -/
theorem the_rule_that_skipped_offline_sources_misses :
    let c := chrony [new, old] [new, old]
    Assumed reachable c τ awake primed base (run two two' unslewed) ∧
      (events reachable (start primed base) (run two two' unslewed)).getLast? =
        some (.read ⟨140004699768, 140005300232⟩ 40000000000) ∧
      τ 40000000000 = 140000000000 := by
  refine ⟨⟨grounds _ _ _ _ (by decide) (by decide)
    (behaves _ _) ?_ ?_ ?_, forward (by decide), single (by decide) (by decide),
    ?_, fun _ _ _ => Int.le_refl _⟩, by decide, by decide⟩ <;> simp only [run, Throughout] <;> decide

/-- The code's rule, on the same run, keeps the carry, and the reading holds
actual time. -/
theorem the_rule_keeps_that_carry :
    (events id (start primed base) (run two two' unslewed)).getLast? =
      some (.read ⟨139999699668, 140010300332⟩ 40000000000) := by decide

/-- A release between a reading's sample and its moment. The run meets every
hypothesis: the kernel is read before chrony's update, and the second refresh
releases the carry before the moment. The reading, made from the copied
reference, holds actual time. Made from the live one with the same kernel
sample, as before #83, it ends 4.7 ms past it. -/
theorem a_release_between_a_sample_and_its_moment :
    let c := chrony [new] [new]
    let soon : Point := ⟨base + up + 2000 + 5 * ms, up + 2000, 100, 0, 0⟩
    let sampled : List Step :=
      [.sample true 300000 (second - 1000) second, .read before base 1000000000,
        .sample true 300000 (10 * second - 1000) (10 * second),
        .read stepped (base + 5 * ms) 10000000000,
        .refresh ⟨100, true, one⟩ (30 * second) (30 * second) (30 * second),
        .sample true 300000 (up - 1000) (up - 1000),
        .refresh ⟨101, true, one'⟩ (up + 1000) (up + 1000) (up + 1000)]
    let steps := sampled ++ [.read soon (base + 5 * ms) 30500002000]
    let live := (sampled.foldl (next id) (start primed base)).world.clock
    Assumed id c τ awake primed base steps ∧ live.carry = Carry.start ∧
      (events id (start primed base) steps).getLast? =
        some (.read ⟨130499701418, 130510302582⟩ 30500002000) ∧
      now live soon true (300000 + slewed (up - 1000) soon) =
        some ⟨130504701518, 130505302482⟩ ∧
      τ 30500002000 = 130500002000 := by
  refine ⟨⟨⟨steady, ⟨by decide, ?_⟩, by decide, behaves _ _, ?_, ?_, ⟨by decide, ?_⟩, ?_,
    by decide⟩, forward (by decide), single (by decide) (by decide), ?_,
    fun _ _ _ => Int.le_refl _⟩, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩
  · simp only [List.cons_append, List.nil_append, Throughout]; decide
  · simp only [List.cons_append, List.nil_append, Throughout]; decide
  · simp only [List.cons_append, List.nil_append, Throughout]; decide
  · simp only [List.cons_append, List.nil_append, Ordered]
    decide
  · simp only [List.cons_append, List.nil_append, Throughout]; decide

/-- #80 breaks `Single` and nothing else: a filtered sample dated after the
step holds a measurement from before it, the carry is released, and the
reading misses. -/
theorem a_filtered_sample_breaks_single :
    let c := chrony [blend] [blend]
    Grounds id c τ awake primed base (run one one' unslewed) ∧ Forward c ∧
      Throughout id (Seen c) (start primed base) (run one one' unslewed) ∧ ¬Single c ∧
      (events id (start primed base) (run one one' unslewed)).getLast? =
        some (.read ⟨140004699768, 140005300232⟩ 40000000000) := by
  refine ⟨grounds _ _ _ _ (by decide) (by decide)
    (behaves _ _) ?_ ?_ ?_, forward (by decide), ?_, ?_, by decide⟩
  iterate 4 (simp only [run, Throughout]; decide)
  intro h
  exact absurd (h (20 * second) blend (by decide)) (by decide)

/-- E53 breaks `Seen` and nothing else. The system clock is stepped 5 ms,
chrony measures that and slews it out, and it is stepped back, with no
reading between. It stands 5 ms behind actual time, the estimate within the
step of it as A12 has it, and nothing is carried. -/
theorem an_unseen_step_undone_breaks_seen :
    let c := chrony [new] [new]
    let late : Point := ⟨base + 40 * second - 5 * ms, 40 * second - 5 * ms, 100, 0, 0⟩
    let steps : List Step :=
      [.sample true 300000 (late.monotonic - 1000) (39 * second), .read late base 40000000000]
    Grounds id c τ awake primed base steps ∧ Forward c ∧ Single c ∧
      ¬Throughout id (Seen c) (start primed base) steps ∧
      events id (start primed base) steps =
        [.read ⟨139994699768, 139995300232⟩ 40000000000] ∧
      τ 40000000000 = 140000000000 := by
  refine ⟨⟨steady, ⟨by decide, ?_⟩, by decide, behaves _ _,
    ?_, ?_, ⟨by decide, ?_⟩, ?_, by decide⟩, forward (by decide), single (by decide) (by decide),
    ?_, by decide, by decide⟩
  · exact ⟨by decide, by decide, trivial⟩
  · simp only [Throughout]; decide
  · simp only [Throughout]; decide
  · simp only [Throughout]; decide
  · exact ⟨by decide, trivial⟩
  · simp only [Throughout]; decide

/-- The time suspended of a host that sleeps once, the kernel counting 4 s from
`monotonic` 5 s. -/
private def sleeper : Suspends where
  total t := if t < 5 * second then 0 else 4 * second
  gap := 0
  mono a b h := by
    have : second = 1000000000 := rfl
    split <;> split <;> omega
  long a b h := by
    have : second = 1000000000 := rfl
    split <;> split <;> omega

private def resumed : Point :=
  ⟨base + 10 * second - 5 * ms, 10 * second - 5 * ms, 100, 4 * second, 4 * second⟩
private def corrected : Point := ⟨base + 40 * second, 40 * second, 100, 4 * second, 4 * second⟩
private def since : Measured := ⟨20 * second, 20 * second, base⟩

/-- A run with a suspend that meets every hypothesis. The kernel puts the sleep
5 ms short, so the system clock comes back that far behind actual time, past
its bound. The reading after the resume is refused. chrony measures, slews the
system clock right, and the carry is released, so the last reading is served
and brackets actual time. -/
theorem a_suspend_that_meets_every_hypothesis :
    let c := chrony [since] [since]
    let steps : List Step :=
      [.sample true 300000 (second - 1000) second, .read before base 1000000000,
        .sample true 300000 (resumed.monotonic - 1000) resumed.monotonic,
        .read resumed base 10000000000,
        .refresh ⟨100, true, one⟩ (30 * second) (30 * second) (30 * second),
        .refresh ⟨101, true, one'⟩ (31 * second) (31 * second) (31 * second),
        .sample true 300000 (corrected.monotonic - 1000) (39 * second),
        .read corrected base 40000000000]
    Assumed id c τ sleeper primed base steps ∧
      resumed.wall - τ 10000000000 = -(5 * ms) ∧
      events id (start primed base) steps =
        [.read ⟨100999699768, 101000300232⟩ 1000000000,
          .read ⟨139999699768, 140000300232⟩ 40000000000] := by
  refine ⟨⟨⟨steady, ⟨by decide, ?_⟩, by decide, behaves _ _, ?_, ?_, ⟨by decide, ?_⟩, ?_,
    by decide⟩, forward (by decide), single (by decide) (by decide), ?_, fun t m _ => ?_⟩,
    by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩
  · simp only [Throughout]; decide
  · simp only [Throughout]; decide
  · simp only [Throughout]; decide
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, trivial⟩
  · simp only [Throughout]; decide
  · have : sleeper.total (lo primed) = 0 := by decide
    have : second = 1000000000 := rfl
    rw [‹sleeper.total (lo primed) = 0›]
    dsimp only [sleeper]
    split <;> omega

/-- chrony holding one sample, measured 10 s before the process started with
the system clock at `d`, and having made `own` of steps. -/
private def holding (d : Int) (own : Int → Int) : Chrony where
  held _ := [⟨-10 * second, -10 * second, d⟩]
  basis _ := [⟨-10 * second, -10 * second, d⟩]
  mark _ := 100
  synced _ := true
  own := own

private theorem holding_behaves (d : Int) (own : Int → Int) : Behaves (holding d own) :=
  ⟨fun _ _ _ _ h => .inl h, fun _ _ _ ne => absurd rfl ne⟩

private theorem holding_forward (d : Int) (own : Int → Int) : Forward (holding d own) :=
  fun _ _ _ all _ _ => all

private theorem holding_single (d : Int) (own : Int → Int) : Single (holding d own) := by
  intro t m h
  cases List.mem_singleton.mp h
  exact Int.le_refl _

/-- A `makestep` at boot. chrony measures the system clock 2 s behind, steps it,
and keeps the sample, shifted. A process that starts then meets every
hypothesis, and its reading holds actual time. -/
theorem a_process_started_after_chronys_own_step :
    let c := holding (base - 2 * second) fun t => if t < -5 * second then 0 else 2 * second
    let steps : List Step := [.sample true 300000 (10 * second - 1000) (10 * second - 1000), .read stepless base 10000000000]
    Assumed id c τ awake primed base steps ∧
      events id (start primed base) steps =
        [.read ⟨109999699768, 110000300232⟩ 10000000000] ∧
      τ 10000000000 = 110000000000 := by
  refine ⟨⟨⟨steady, ⟨by decide, ?_⟩, by decide, holding_behaves _ _, ?_, ?_, ⟨by decide, ?_⟩, ?_,
    by decide⟩, holding_forward _ _, holding_single _ _, ?_, fun _ _ _ => Int.le_refl _⟩,
    by decide, by decide⟩
  · exact ⟨by decide, by decide, trivial⟩
  · simp only [Throughout]; decide
  · simp only [Throughout]; decide
  · simp only [Throughout]; decide
  · exact ⟨by decide, trivial⟩
  · simp only [Throughout]; decide

/-- E41 breaks `Seen` and nothing else. Someone else steps the system clock
5 ms ahead before the process starts, so chrony's sample stays where it was
taken, and the reading misses by 4.7 ms. -/
theorem an_unmeasured_step_before_the_start_breaks_seen :
    let c := holding base fun _ => 0
    let m : Point := ⟨base + 5 * ms, 0, 100, 0, 0⟩
    let late : Point := ⟨base + 10 * second + 5 * ms, 10 * second, 100, 0, 0⟩
    let steps : List Step := [.sample true 300000 (late.monotonic - 1000) (late.monotonic - 1000),
      .read late (base + 5 * ms) 10000000000]
    Grounds id c τ awake m (base + 5 * ms) steps ∧ Forward c ∧ Single c ∧
      ¬Throughout id (Seen c) (start m (base + 5 * ms)) steps ∧
      events id (start m (base + 5 * ms)) steps =
        [.read ⟨110004699768, 110005300232⟩ 10000000000] ∧
      τ 10000000000 = 110000000000 := by
  refine ⟨⟨steady, ⟨by decide, ?_⟩, by decide, holding_behaves _ _, ?_, ?_, ⟨by decide, ?_⟩, ?_,
    by decide⟩, holding_forward _ _, holding_single _ _, ?_, by decide, by decide⟩
  · exact ⟨by decide, by decide, trivial⟩
  · simp only [Throughout]; decide
  · simp only [Throughout]; decide
  · simp only [Throughout]; decide
  · exact ⟨by decide, trivial⟩
  · simp only [Throughout]; decide

/-- #82: chrony takes in a sample from before the step after `settle` has
released the carry, from an older dump it reloads, or interleaved, from a
source that had no sample at the release. Each breaks `Forward` and nothing
else, and the reading misses. -/
theorem a_late_old_sample_breaks_forward :
    ∀ then' ∈ [[old], [new, ⟨2 * second, 2 * second, base⟩]],
      let c := chrony [new] then'
      Grounds id c τ awake primed base (run one one' unslewed) ∧ Single c ∧
        Throughout id (Seen c) (start primed base) (run one one' unslewed) ∧ ¬Forward c ∧
        (events id (start primed base) (run one one' unslewed)).getLast? =
          some (.read ⟨140004699768, 140005300232⟩ 40000000000) := by
  intro then' h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  all_goals
    refine ⟨grounds _ _ _ _ (by decide) (by decide) (behaves _ _) ?_ ?_ ?_,
      single (by decide) (by decide), ?_, ?_, by decide⟩
    iterate 4 (simp only [run, Throughout]; decide)
    intro h
  · exact absurd (h (31 * second) (10 * second) (by decide) (by decide) (36 * second) (by decide)
      old (by decide)) (by decide)
  · exact absurd (h (31 * second) (10 * second) (by decide) (by decide) (36 * second) (by decide)
      ⟨2 * second, 2 * second, base⟩ (by decide)) (by decide)

end BoundedClock.Linux
