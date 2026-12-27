import BoundedClock.Take
import BoundedClock.Bracket

/-!
# The guarantees over a clock's history

G1 to G5, G7 to G11, G14 and G15 for an `NtpClock` built by one sync and then
syncing and reading in any order, with and without a UTC leap. G14 and G15 rest
on no assumption.

Time is physical here: `unleapt i` is what actual time at the instant `i`
would be had there been no leap, so a difference of it is time that passed,
which is what A5, A6 and A11 are about. Actual time is `unleapt` plus `shift`,
0 until a leap and the second it moves Unix time from then on.
-/

namespace BoundedClock.History

open Leap Across Sample Drift Taken Measured Meet Now Select Vote Take Guarantees

variable {unleapt : Nat → Nat} {q : Int} {φ phys : Taken.Taken → Int}

/-! ## What a sync's answers rest on -/

/-- One answer of a sync: the moment its request was sent and the instant of
it, `measure`'s sample, the sample aged to the moment the sync stores it, the
pause that left T4 short, the leap it announced, and whether its server is
correct (A2). -/
structure Heard (α : Type) where
  sent : Taken.Moment
  inst : Nat
  s0 : Sample.Sample
  s1 : Sample.Sample
  leap : Option α
  honest : Bool

def Heard.marked {α : Type} (h : Heard α) : (Sample.Sample × Option α) × Bool :=
  ((h.s1, h.leap), h.honest)

/-- A correct server's answer. `u₀` and `u₁` are `unleapt` time when the
request was sent and when the sample was stored. The server read its clock at
`R2` as it received and `R3` as it transmitted, physical times in order
between the two (A3), within the root distance and precision it claims of
actual time then, `R + shift R` (A2), which `from_ntp` floored and resolved
(A8). The exchange may span a leap. A5 and A6 hold from the request to the
stored moment, asked only where no suspend fell.

`aging` is A3 and A5 from the reply to the stored moment: T4 counted `x.t4 -
x.t1` of the unslewed time the sample is aged over, and the rest passed after
`R3`, short by no more than the drift. `counted` bounds what T4 counts, which
a clock read that stalls can lengthen. -/
structure Correct (shift : Int → Int) (u₀ u₁ : Int) (sent stamped : Taken.Moment)
    (s0 : Sample.Sample) where
  x : Ntp.Exchange
  delay : Nat
  dispersion : Nat
  n : Nat
  r2 : Int
  r3 : Int
  t1 : x.t1 = sent.wall
  received : 0 ≤ x.t4 ∧ x.t4 ≤ u64Max
  t2 : x.t2 = Ntp.fromNtp r2 x.t1
  t3 : x.t3 = Ntp.fromNtp r3 x.t1
  words : delay < 4294967296 ∧ dispersion < 4294967296
  measures : Ntp.sample x delay dispersion n = some s0
  R2 : Int
  R3 : Int
  near2 : (R2 + shift R2 - x.t2) * Ntp.claimW n ≤
      Ntp.claimC delay dispersion n + Ntp.claimW n ∧
    (x.t2 - (R2 + shift R2)) * Ntp.claimW n ≤ Ntp.claimC delay dispersion n
  near3 : (R3 + shift R3 - x.t3) * Ntp.claimW n ≤
      Ntp.claimC delay dispersion n + Ntp.claimW n ∧
    (x.t3 - (R3 + shift R3)) * Ntp.claimW n ≤ Ntp.claimC delay dispersion n
  order : u₀ ≤ R2 ∧ R2 ≤ R3
  replied : R3 ≤ u₁
  aging : R3 + (stamped.unslewed - sent.unslewed - (x.t4 - x.t1)) -
    drift (stamped.unslewed - sent.unslewed) ≤ u₁
  counted : x.t1 ≤ x.t4 ∧ x.t4 - x.t1 ≤ u₁ - u₀ + Leap.day
  a6 : A6 sent stamped u₀ u₁
  a5 : ¬sent.suspendedBefore stamped → A5 (stamped.unslewed - sent.unslewed) a6.counted
  seen : ¬sent.suspendedBefore stamped → a6.Seen (drift (stamped.unslewed - sent.unslewed))

/-- A6 doesn't depend on where actual time is counted from. -/
def moveA6 {sent stamped : Taken.Moment} {τ₀ τ₁ : Int} (a : A6 sent stamped τ₀ τ₁) (σ : Int) :
    A6 sent stamped (τ₀ + σ) (τ₁ + σ) where
  counted := a.counted
  pause := a.pause
  read₀ := a.read₀ + σ
  read₁ := a.read₁ + σ
  stepped := a.stepped
  split := by have := a.split; omega
  paused := a.paused
  near₀ := by have := a.near₀; omega
  near₁ := by have := a.near₁; omega
  system := by have := a.system; omega

/-- What `measure`'s sample says of a correct server, wherever its stamps fell
about a leap. -/
theorem correct_reaches {shift : Int → Int} {u₀ u₁ : Int} {sent stamped : Taken.Moment}
    {s0 : Sample.Sample} (c : Correct shift u₀ u₁ sent stamped s0) (valid : sent.Valid) :
    s0.Valid ∧ s0.offset - s0.bound ≤ c.R3 + shift c.R3 - c.x.t4 ∧
      c.R2 + shift c.R2 - c.x.t1 ≤ s0.offset + s0.bound := by
  have sentOk : 0 ≤ c.x.t1 ∧ c.x.t1 ≤ u64Max := by
    rw [c.t1]; unfold Taken.Moment.Valid at valid; omega
  obtain ⟨lo, hi⟩ := Ntp.bound_fits (n := c.n) sentOk c.received c.t2 c.t3 c.words
  have W : (0 : Int) < Ntp.claimW c.n := by
    have := Nat.two_pow_pos c.n; unfold Ntp.claimW; omega
  have covered : (Ntp.claimC c.delay c.dispersion c.n : Int) ≤
      (Ntp.rootDistance c.delay c.dispersion + Ntp.precision c.n : Int) * Ntp.claimW c.n := by
    exact_mod_cast Ntp.claim_covered c.delay c.dispersion c.n
  have wider : (Ntp.claimC c.delay c.dispersion c.n : Int) + Ntp.claimW c.n ≤
      (Ntp.rootDistance c.delay c.dispersion + Ntp.precision c.n + 1 : Int) * Ntp.claimW c.n := by
    rw [Int.add_mul _ 1, Int.one_mul]
    omega
  have e2 := Int.le_of_mul_le_mul_right (Int.le_trans c.near2.1 wider) W
  have e3 := Int.le_of_mul_le_mul_right (Int.le_trans c.near3.2 covered) W
  have reaches := Ntp.bound_reaches c.x
    (Ntp.rootDistance c.delay c.dispersion + Ntp.precision c.n + 1)
  have measured := c.measures
  unfold Ntp.sample at measured
  split at measured
  · rename_i fits
    have o : s0.offset = Ntp.offset c.x :=
      (congrArg Sample.Sample.offset (Option.some.inj measured)).symm
    have b : s0.bound = Ntp.bound c.x
        (Ntp.rootDistance c.delay c.dispersion + Ntp.precision c.n + 1) := by
      rw [← congrArg Sample.Sample.bound (Option.some.inj measured)]
      simp only [toU64, lo, hi, and_self, ite_true]
    unfold Sample.Sample.Valid
    rw [o, b]
    exact ⟨⟨fits.1, fits.2, lo, hi⟩, by omega, by omega⟩
  · cases measured

/-- A correct server's lower end falls no further below the request than the
exchange took and twice the widest claim the wire fields carry. -/
theorem correct_low {shift : Int → Int} {u₀ u₁ : Int} {sent stamped : Taken.Moment}
    {s0 : Sample.Sample} (c : Correct shift u₀ u₁ sent stamped s0) (valid : sent.Valid) :
    min (c.R2 + shift c.R2 - c.x.t1) (c.R3 + shift c.R3 - c.x.t4) - 196612000000000 ≤
        s0.offset - s0.bound ∧
      s0.bound ≤ max 0 (c.x.t4 - c.x.t1 + (c.R2 + shift c.R2) - (c.R3 + shift c.R3)) +
        196612000000000 := by
  have sentOk : 0 ≤ c.x.t1 ∧ c.x.t1 ≤ u64Max := by
    rw [c.t1]; unfold Taken.Moment.Valid at valid; omega
  obtain ⟨lo, hi⟩ := Ntp.bound_fits (n := c.n) sentOk c.received c.t2 c.t3 c.words
  have W : (0 : Int) < Ntp.claimW c.n := by
    have := Nat.two_pow_pos c.n; unfold Ntp.claimW; omega
  have covered : (Ntp.claimC c.delay c.dispersion c.n : Int) ≤
      (Ntp.rootDistance c.delay c.dispersion + Ntp.precision c.n : Int) * Ntp.claimW c.n := by
    exact_mod_cast Ntp.claim_covered c.delay c.dispersion c.n
  have wider : (Ntp.claimC c.delay c.dispersion c.n : Int) + Ntp.claimW c.n ≤
      (Ntp.rootDistance c.delay c.dispersion + Ntp.precision c.n + 1 : Int) * Ntp.claimW c.n := by
    rw [Int.add_mul _ 1, Int.one_mul]
    omega
  have e2 := Int.le_of_mul_le_mul_right (Int.le_trans c.near2.1 wider) W
  have e3 := Int.le_of_mul_le_mul_right (Int.le_trans c.near3.1 wider) W
  have f2 := Int.le_of_mul_le_mul_right (Int.le_trans c.near2.2 covered) W
  have f3 := Int.le_of_mul_le_mul_right (Int.le_trans c.near3.2 covered) W
  have root : Ntp.rootDistance c.delay c.dispersion ≤ 98304000000001 := by
    have := Ntp.ceilDiv_le ((c.delay + 2 * c.dispersion) * 1000000000) 131072
    have := c.words
    unfold Ntp.rootDistance
    omega
  have fine : Ntp.precision c.n ≤ 1000000001 := by
    have := Ntp.ceilDiv_le 1000000000 (2 ^ min c.n 127)
    have := Nat.div_le_self 1000000000 (2 ^ min c.n 127)
    unfold Ntp.precision
    omega
  have measured := c.measures
  unfold Ntp.sample at measured
  split at measured
  · have o : s0.offset = Ntp.offset c.x :=
      (congrArg Sample.Sample.offset (Option.some.inj measured)).symm
    have b : s0.bound = Ntp.bound c.x
        (Ntp.rootDistance c.delay c.dispersion + Ntp.precision c.n + 1) := by
      rw [← congrArg Sample.Sample.bound (Option.some.inj measured)]
      simp only [toU64, lo, hi, and_self, ite_true]
    rw [o, b]
    unfold Ntp.bound Ntp.offset Ntp.roundTrip Ntp.half
    refine ⟨?_, by omega⟩
    split <;> omega
  · cases measured

/-- A sync's answers, as `agree` takes them into the sample it stores: each
moved to the stored moment (a fault in any fails the sync), fewer than half
false (A2), each correct one `Correct`, and `vote`'s sample over them. The
actual offset at the stored moment fits an `i64` with a second to spare, as A8
has it. -/
structure Answers {α : Type} (shift : Int → Int) (unleapt : Nat → Nat) (start stored : Nat)
    (s : Take.Synced) (heard : List (Heard α)) : Prop where
  aged : ∀ h ∈ heard, Aged.aged h.s0 h.sent s.taken.moment = some h.s1
  valid : ∀ h ∈ heard, h.s0.Valid ∧ h.s1.Valid ∧ h.sent.Valid
  stamped : s.taken.moment.Valid
  later : ∀ h ∈ heard, h.sent.unslewed ≤ s.taken.moment.unslewed
  instants : ∀ h ∈ heard, start ≤ h.inst ∧ h.inst ≤ stored
  enough : minAnswers ≤ heard.length
  majority : heard.length < 2 * heard.countP (·.honest)
  correct : ∀ h ∈ heard, h.honest = true → Nonempty
    (Correct shift (unleapt h.inst) (unleapt stored) h.sent s.taken.moment h.s0)
  voted : ∃ (heed : List α → List α) (es : List Edge) (v : Vote.Vote α), es.Pairwise Edge.Le ∧
    es.Perm (edges (ranges ((heard.map Heard.marked).map (·.1)))) ∧
    vote heed ((heard.map Heard.marked).map (·.1)) es = .ok v ∧ s.taken.sample = v.sample
  fits : i64Min + 1000000000 ≤ (unleapt stored : Int) - s.taken.moment.wall ∧
    (unleapt stored : Int) - s.taken.moment.wall ≤ i64Max - 1000000000

/-- The sample `Answers` stores is the one `Take.agree` gives for them. -/
theorem answers_agreed {α : Type} {shift : Int → Int} {start stored : Nat} {s : Take.Synced}
    {heard : List (Heard α)} (a : Answers shift unleapt start stored s heard) :
    ∃ heed es, es.Pairwise Edge.Le ∧
      es.Perm (edges (ranges ((heard.map fun h => some (h.s1, h.leap)).filterMap id))) ∧
      agree heed (heard.map fun h => some (h.s1, h.leap)) es s.taken.moment = some s.taken := by
  obtain ⟨heed, es, v, sorted, perm, voted, sample⟩ := a.voted
  have m : (heard.map fun h => some (h.s1, h.leap)).filterMap id =
      (heard.map Heard.marked).map (·.1) := by
    simp [Heard.marked, List.filterMap_map, Function.comp_def]
  refine ⟨heed, es, sorted, m ▸ perm, ?_⟩
  unfold agree
  rw [ite_eq_left (by simp), m, voted]
  dsimp only
  rw [← sample]

/-- When every correct server's stamps fell on one side of any leap, the
stored sample holds the actual offset on that side's scale. -/
theorem answers_hold {α : Type} {shift : Int → Int} {start stored : Nat} {s : Take.Synced}
    {heard : List (Heard α)} {σ : Int} (a : Answers shift unleapt start stored s heard)
    (small : -1000000000 ≤ σ ∧ σ ≤ 1000000000)
    (side : ∀ h ∈ heard, h.honest = true → ∀ c : Correct shift (unleapt h.inst) (unleapt stored)
      h.sent s.taken.moment h.s0, shift c.R2 = σ ∧ shift c.R3 = σ) :
    InRange s.taken.sample ((unleapt stored : Int) + σ - s.taken.moment.wall) := by
  obtain ⟨heed, es, v, sorted, perm, voted, sample⟩ := a.voted
  have each : ∀ m ∈ heard.map Heard.marked, m.2 = true →
      InRange m.1.1 ((unleapt stored : Int) + σ - s.taken.moment.wall) := by
    intro m hm honest
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hm
    obtain ⟨c⟩ := a.correct h hh honest
    obtain ⟨s2, s3⟩ := side h hh honest c
    have valid := a.valid h hh
    obtain ⟨measured, lower, upper⟩ := correct_reaches c valid.2.2
    rw [s3] at lower
    rw [s2] at upper
    have fits := a.fits
    have t1 := c.t1
    refine ⟨Aged.aged_lower measured valid.2.2 a.stamped (a.later h hh) (by omega) ?_
      (a.aged h hh), ?_⟩
    · have e : Taken.elapsed h.sent s.taken.moment =
          s.taken.moment.unslewed - h.sent.unslewed := by
        have := a.later h hh
        simp only [Taken.elapsed]; omega
      have := c.aging
      rw [e]
      omega
    · have up := Aged.aged_upper (e := -σ) measured valid.2.2 a.stamped (a.later h hh) c.a6
        c.a5 c.seen (by omega) (by have := c.order; omega) (a.aged h hh)
      show _ ≤ h.s1.offset + h.s1.bound
      omega
  have held := Bracket.votes_hold (heed := heed) (marked := heard.map Heard.marked) (es := es)
    (θ := (unleapt stored : Int) + σ - s.taken.moment.wall)
    (fun m hm => by obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hm; exact (a.valid h hh).2.1)
    (by simpa using a.enough) sorted perm
    (by simpa [List.countP_map, Function.comp_def, Heard.marked] using a.majority) each
  obtain ⟨v', hv', held⟩ := held
  rw [voted] at hv'
  cases hv'
  rw [sample]
  exact held

/-! ## Readings -/

/-- A sample of the window that holds actual time, on the scale `σ` past
`unleapt`, at its moment: the integer time `vote` keeps, and the finer one A11
is read on. -/
structure Good (q : Int) (φ phys : Taken.Taken → Int) (σ : Int) (t : Taken.Taken) : Prop where
  held : InRange t.sample (phys t + σ - t.moment.wall)
  fine : Held q t (φ t + q * σ)
  nanos : 0 ≤ phys t + σ

/-- What reading the window at the moment `m`, at the instant `p`, rests on:
A6 for each sample from its moment to `m`; A5 and A11 on the unslewed count
between them; and A11's steady rate across the window, on `φ`, `unleapt` time
in units of `1/q` ns. None of it mentions a leap. `take` reads the window this
way too, at the moment of the sample it stores. -/
def Assumed (unleapt : Nat → Nat) (q : Int) (φ phys : Taken.Taken → Int) (w : Window)
    (m : Taken.Moment) (p : Nat) : Prop :=
  m.Valid ∧ ∃ num den : Int, 0 < den ∧ Measured.Steady q φ num den w.samples ∧
    ∀ t ∈ w.samples, Nonempty (Read w.drift num den t m (phys t) (unleapt p))

def AssumedAt (unleapt : Nat → Nat) (q : Int) (φ phys : Taken.Taken → Int) (w : Window) :
    Event → Prop
  | .sync _ stored s => Assumed unleapt q φ phys w s.taken.moment stored
  | .read m p => Assumed unleapt q φ phys w m p

/-- `P` of each event, at the window the clock has as it happens. -/
def Along (P : Window → Event → Prop) (w : Window) : List Event → Prop
  | [] => True
  | e :: es => P w e ∧ Along P (step w e) es

theorem reading_holds {w : Window} {m : Taken.Moment} {p : Nat} {r : Span} {σ : Int} (hq : 0 < q)
    (good : ∀ t ∈ w.samples, Good q φ phys σ t) (assumed : Assumed unleapt q φ phys w m p)
    (nanos : 0 ≤ (unleapt p : Int) + σ ∧ (unleapt p : Int) + σ ≤ u64Max)
    (read : w.read m = some r) : r.Brackets ((unleapt p : Int) + σ).toNat := by
  obtain ⟨valid, num, den, hd, steady, reads⟩ := assumed
  refine now_brackets_measured (q := q) (num := num) (den := den) (τ := fun t => φ t + q * σ)
    hq hd (fun t ht => (good t ht).fine) (fun a ha b hb => ?_) (fun t ht => ?_) nanos valid read
  · have := steady a ha b hb
    have same : deviation q (fun t => φ t + q * σ) a b = deviation q φ a b := by
      unfold deviation; dsimp only; omega
    rw [same]
    exact this
  · obtain ⟨rd⟩ := reads t ht
    have g := good t ht
    have moved : Read (of (window w.older w.newest)) num den t m (phys t + σ) ((unleapt p : Int) + σ) :=
      { a6 := moveA6 rd.a6 σ, seen := rd.seen, counted := rd.counted, nanos := g.nanos
        valid := rd.valid }
    exact ⟨phys t + σ, ⟨moved⟩, g.held⟩

/-! ## What `take` keeps -/

theorem take_samples {w : Window} {s : Take.Synced} {t : Taken.Taken}
    (h : t ∈ (take w s).1.samples) : t ∈ w.samples ∨ t = s.taken := by
  unfold take at h
  split at h
  · exact .inl h
  · rename_i leaps cleared _
    split at h
    · exact .inl h
    · rename_i ours _
      have appended : t ∈ (w.appended s.taken leaps).samples → t ∈ w.samples ∨ t = s.taken := by
        intro h
        unfold Window.appended Window.samples window at h
        simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | h
        · refine .inl ?_
          have : t ∈ w.compared s.taken.moment := by
            split at h
            · exact List.mem_of_mem_drop h
            · exact h
          exact (List.mem_filter.mp this).1
        · exact .inr h
      dsimp only at h
      unfold Window.next at h
      split at h
      · simp only [Window.samples, window, List.nil_append, List.mem_singleton] at h
        exact .inr h
      · exact appended h

theorem take_good {w : Window} {s : Take.Synced} {P : Taken.Taken → Prop}
    (old : ∀ t ∈ w.samples, P t) (fresh : P s.taken) : ∀ t ∈ (take w s).1.samples, P t := by
  intro t ht
  rcases take_samples ht with h | h
  · exact old t h
  · exact h ▸ fresh

/-- A sample read at its own moment holds what it holds. -/
theorem own_range {t : Taken.Taken} {g : Drifting} {p : Int × Int} {τ : Int}
    (valid : t.moment.Valid) (baseline : 0 ≤ g.baseline) (held : InRange t.sample (τ - t.moment.wall))
    (read : Taken.range t t.moment g = some p) : Meet.Holds τ p := by
  unfold Taken.range at read
  generalize hw : widening _ _ = widen at read
  cases widen with
  | none => cases read
  | some w =>
    simp only [Option.map, Option.some.injEq] at read
    subst read
    unfold Taken.Moment.Valid at valid
    have hw := (widening_some (by omega) hw).2
    have e : Taken.elapsed t.moment t.moment = 0 := by simp [Taken.elapsed]
    have g0 : grown g 0 = 0 := by
      simp only [grown, driftAt, Int.zero_sub, u64Max]
      rw [Int.min_eq_left baseline, show max 0 (-g.baseline) = 0 by omega]
      simp only [Int.zero_mul, Int.zero_add]
      omega
    have w0 : 0 ≤ w := by unfold u64Max at hw; omega
    unfold Meet.Holds
    unfold InRange at held
    simp only [e, g0]
    omega

/-- The older ranges, read at the fresh sample's moment, hold `unleapt` time
then. -/
theorem earlier_holds {w : Window} {m : Taken.Moment} {p : Nat} (hq : 0 < q)
    (good : ∀ t ∈ w.samples, Good q φ phys 0 t) (assumed : Assumed unleapt q φ phys w m p)
    (nanos : (unleapt p : Int) ≤ u64Max) : ∀ x ∈ w.earlier m, Meet.Holds (unleapt p) x := by
  intro x hx
  obtain ⟨valid, num, den, hd, steady, reads⟩ := assumed
  obtain ⟨t, ht, read⟩ := List.mem_filterMap.mp hx
  obtain ⟨rd⟩ := reads t ht
  have g := good t ht
  exact range_contains_measured (q := q) (τ := φ) (num := num) (den := den) rd.a6 rd.seen hq hd
    (fun a ha => by have := (good a ha).fine; rwa [Int.mul_zero, Int.add_zero] at this) steady
    rd.counted ⟨rd.nanos, nanos⟩ ⟨rd.valid, valid⟩ (by have := g.held; rwa [Int.add_zero] at this)
    read

theorem drift_baseline (w : Window) : 0 ≤ w.drift.baseline := (of_within w.samples).2.2

/-- Without a leap the fresh sample agrees with the window as it is, so a
sync never faults `Drifted` for a disagreement. -/
theorem as_is_without_a_leap {w : Window} {s : Take.Synced} {p : Nat} {ours : Int × Int}
    (hq : 0 < q) (good : ∀ t ∈ w.samples, Good q φ phys 0 t)
    (assumed : Assumed unleapt q φ phys w s.taken.moment p) (nanos : (unleapt p : Int) ≤ u64Max)
    (fresh : InRange s.taken.sample ((unleapt p : Int) - s.taken.moment.wall))
    (read : range s.taken s.taken.moment w.drift = some ours) : w.asIs s.taken ours = true := by
  have old := earlier_holds hq good assumed nanos
  have new := own_range assumed.1 (drift_baseline w) fresh read
  have := moved_after_the_leap (step := 0) old (by rwa [Int.add_zero])
  unfold Window.asIs agrees
  rw [Option.isSome_iff_ne_none]
  exact this

/-! ## No leap -/

/-- A sync where actual time is `unleapt`: a smeared timescale, or UTC with no
leap, announced or not. -/
structure Smooth (unleapt : Nat → Nat) (q : Int) (φ phys : Taken.Taken → Int) (start stored : Nat)
    (s : Take.Synced) : Prop where
  answers : ∃ (α : Type) (heard : List (Heard α)), Answers (fun _ => 0) unleapt start stored s heard
  phys : phys s.taken = unleapt stored
  fine : Held q s.taken (φ s.taken)

theorem smooth_good {start stored : Nat} {s : Take.Synced}
    (h : Smooth unleapt q φ phys start stored s) : Good q φ phys 0 s.taken := by
  obtain ⟨_, _, a⟩ := h.answers
  have held := answers_hold (σ := 0) a (by omega) (fun _ _ _ _ => ⟨rfl, rfl⟩)
  refine ⟨?_, by rw [Int.mul_zero, Int.add_zero]; exact h.fine, by rw [h.phys]; omega⟩
  rw [h.phys]
  exact held

def SmoothAt (unleapt : Nat → Nat) (q : Int) (φ phys : Taken.Taken → Int) : Event → Prop
  | .sync start stored s => Smooth unleapt q φ phys start stored s
  | .read _ _ => True

theorem smooth_raws {es : List Event} {w : Window} (hq : 0 < q)
    (nanos : ∀ i, (unleapt i : Int) ≤ u64Max) (good : ∀ t ∈ w.samples, Good q φ phys 0 t)
    (assumed : Along (AssumedAt unleapt q φ phys) w es)
    (syncs : ∀ e ∈ es, SmoothAt unleapt q φ phys e) :
    ∀ x ∈ raws w es, x.1.Brackets (unleapt x.2) := by
  induction es generalizing w with
  | nil => simp [raws]
  | cons e rest ih =>
    obtain ⟨here, tail⟩ := assumed
    have rest' := fun x hx => syncs x (List.mem_cons_of_mem _ hx)
    cases e with
    | sync start stored s =>
      exact ih (take_good good (smooth_good (syncs _ List.mem_cons_self))) tail rest'
    | read m p =>
      have later := ih good tail rest'
      intro x hx
      rcases mem_raws_read.mp hx with ⟨r, hr, rfl⟩ | hx
      · have := reading_holds hq good here ⟨by omega, by have := nanos p; omega⟩ hr
        rwa [Int.add_zero, Int.toNat_natCast] at this
      · exact later x hx

/-! ## A leap -/

/-- A UTC leap at the end of the month ending at `monthEnd`. -/
structure Jump where
  deleted : Bool
  monthEnd : Nat

def Jump.step (J : Jump) : Int := if J.deleted then 1000000000 else -1000000000

def Jump.at (J : Jump) : Nat := leapsAt J.deleted J.monthEnd

def Jump.shift (J : Jump) (R : Int) : Int := if R < J.at then 0 else J.step

def Jump.actual (J : Jump) (unleapt : Nat → Nat) : Nat → Nat :=
  Across.actual J.deleted J.monthEnd unleapt

/-- The instant is past the leap, and actual time past the month's end. -/
def Jump.Past (J : Jump) (unleapt : Nat → Nat) (i : Nat) : Prop :=
  J.at ≤ unleapt i ∧ J.monthEnd ≤ J.actual unleapt i

/-- A9, with room for the second a leap moves actual time. -/
def Ranged (unleapt : Nat → Nat) : Prop :=
  ∀ i, 1000000000 ≤ unleapt i ∧ (unleapt i : Int) + 1000000000 ≤ u64Max

theorem Jump.step_small (J : Jump) : -1000000000 ≤ J.step ∧ J.step ≤ 1000000000 := by
  unfold Jump.step; split <;> omega

theorem second_eq : Leap.second = 1000000000 := rfl

theorem Jump.actual_after (J : Jump) (real : Leap.second ≤ J.monthEnd) {i : Nat}
    (after : J.at ≤ unleapt i) : (J.actual unleapt i : Int) = unleapt i + J.step := by
  have := second_eq
  unfold Jump.at leapsAt at after
  unfold Jump.actual Across.actual leapsAt Jump.step
  cases h : J.deleted <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at * <;> split <;> omega

theorem Jump.past_later (J : Jump) (steady : Guarantees.Steady unleapt)
    {i j : Nat} (h : J.Past unleapt i) (le : i ≤ j) :
    J.Past unleapt j := by
  have := steady i j le
  exact ⟨by have := h.1; omega, Nat.le_trans h.2
    (actual_steady_after steady (deleted := J.deleted) (monthEnd := J.monthEnd) h.1 i j
      (Nat.le_refl _) le)⟩

/-- `Taken::middle`, `earliest` and `latest`, the ends `spanned` takes. -/
def middleOf (s : Sample.Sample) (m : Taken.Moment) : Int := max 0 (min u64Max (m.wall + s.offset))

def earliestOf (s : Sample.Sample) (m : Taken.Moment) : Nat := (max 0 (middleOf s m - s.bound)).toNat

def latestOf (s : Sample.Sample) (m : Taken.Moment) : Nat := (min u64Max (middleOf s m + s.bound)).toNat

/-- The widest of the answers' widenings, as `spanned` takes it. -/
def widest {α : Type} (heard : List (Heard α)) (stamped : Taken.Moment) : Nat :=
  (heard.map fun h => ((Taken.widening h.sent stamped).getD u64Max).toNat).foldl max 0

theorem le_foldl_max {l : List Nat} {a x : Nat} (h : x ∈ l ∨ x ≤ a) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simpa using h
  | cons y rest ih =>
    refine ih ?_
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr (Nat.le_max_right _ _)
      · exact .inl h
    · exact .inr (Nat.le_trans h (Nat.le_max_left _ _))

theorem le_widest {α : Type} {heard : List (Heard α)} {stamped : Taken.Moment} {h : Heard α}
    {w : Int} (mem : h ∈ heard) (widened : Taken.widening h.sent stamped = some w) :
    w.toNat ≤ widest heard stamped :=
  le_foldl_max (.inl (List.mem_map.mpr ⟨h, mem, by rw [widened]; rfl⟩))

/-- What `spanned` takes off the median of the lower ends, before its second. -/
def unseen {α : Type} (heard : List (Heard α)) (stamped : Taken.Moment) (since : Nat) : Nat :=
  since + (drift since).toNat + widest heard stamped

/-- A5 and A6 over the whole sync, from its first request to its stored moment,
as they're asked over each answer's own span. `since` is the unslewed time
between, from the least count any request was sent at, as `spanned` takes it. -/
def First {α : Type} (unleapt : Nat → Nat) (start stored : Nat) (stamped : Taken.Moment)
    (heard : List (Heard α)) (since : Nat) : Prop :=
  ∃ f ∈ heard, f.inst = start ∧ (∀ h ∈ heard, f.sent.unslewed ≤ h.sent.unslewed) ∧
    (since : Int) = stamped.unslewed - f.sent.unslewed ∧
    ∃ a6 : A6 f.sent stamped (unleapt start) (unleapt stored),
      (¬f.sent.suspendedBefore stamped → A5 (stamped.unslewed - f.sent.unslewed) a6.counted) ∧
      (¬f.sent.suspendedBefore stamped → a6.Seen (drift (stamped.unslewed - f.sent.unslewed)))

/-- A sync's answers and what it computed from them: the sample `vote` gives,
the ends of `spanned`, and the leap `leap_at` notes. The last part of
`answers` asks that the sync, with what `spanned` took off it, not have run past twenty days: only so
is it known to note no other month's leap. A11's finer time is asked on the
scale the stored sample is on. -/
structure Sync (J : Jump) (unleapt : Nat → Nat) (q : Int) (φ phys : Taken.Taken → Int)
    (start stored : Nat) (s : Take.Synced) : Prop where
  answers : ∃ (α : Type) (heard : List (Heard α)) (lows highs : List (Nat × Bool)) (since : Nat),
    Answers J.shift unleapt start stored s heard ∧
    lows.Pairwise (fun a b => a.1 ≤ b.1) ∧ highs.Pairwise (fun a b => a.1 ≤ b.1) ∧
    lows.Perm (heard.map fun h => (earliestOf h.s0 h.sent, h.honest)) ∧
    highs.Perm (heard.map fun h => (latestOf h.s1 s.taken.moment, h.honest)) ∧
    s.begun = spannedBegun (lows.map (·.1)) (unseen heard s.taken.moment since) ∧
    s.ended = median (highs.map (·.1)) ∧
    First unleapt start stored s.taken.moment heard since ∧
    unleapt stored + unseen heard s.taken.moment since ≤ unleapt start + 20 * Leap.day
  announced : ∀ c, s.announced = some c →
    c.monthEnd = monthEndOf s.begun ∧ c.monthEnd ≤ s.begun + Leap.day
  phys : phys s.taken = unleapt stored
  before : unleapt stored < J.at → Held q s.taken (φ s.taken)
  after : J.at ≤ unleapt start → Held q s.taken (φ s.taken + q * J.step)

variable {J : Jump} {start stored : Nat} {s : Take.Synced}

theorem sync_before (h : Sync J unleapt q φ phys start stored s) (early : unleapt stored < J.at) :
    Good q φ phys 0 s.taken := by
  obtain ⟨α, heard, _, _, _, a, _⟩ := h.answers
  have held := answers_hold (σ := 0) a (by omega) (fun x hx _ c => by
    have := c.order; have := c.replied
    have h1 : c.R2 < J.at := by omega
    have h2 : c.R3 < J.at := by omega
    exact ⟨ite_eq_left h1, ite_eq_left h2⟩)
  refine ⟨by rw [h.phys]; exact held, by rw [Int.mul_zero, Int.add_zero]; exact h.before early,
    by rw [h.phys]; omega⟩

theorem sync_after (ranged : Ranged unleapt) (steady : Guarantees.Steady unleapt)
    (h : Sync J unleapt q φ phys start stored s) (late : J.at ≤ unleapt start) :
    Good q φ phys J.step s.taken := by
  obtain ⟨α, heard, _, _, _, a, _⟩ := h.answers
  have held := answers_hold (σ := J.step) a J.step_small (fun x hx _ c => by
    have := c.order; have := (a.instants x hx).1
    have := steady start x.inst this
    have h1 : ¬c.R2 < J.at := by omega
    have h2 : ¬c.R3 < J.at := by omega
    exact ⟨ite_eq_right h1, ite_eq_right h2⟩)
  refine ⟨by rw [h.phys]; exact held, h.after late, ?_⟩
  rw [h.phys]
  have := (ranged stored).1
  have := J.step_small
  omega

theorem drift_nonneg {e : Int} (h : 0 ≤ e) : 0 ≤ drift e := by
  have := Int.mul_nonneg h (show (0 : Int) ≤ maxDriftPpb by decide)
  unfold drift driftAt u64Max
  omega

theorem whole_le {x y el G sys slewed unc w U : Int}
    (reaches : x - y - el ≤ G + max (sys - slewed) (slewed - sys) + unc)
    (widened : w = min U (max (sys - slewed) (-(sys - slewed)) + unc)) (top : x ≤ U)
    (y0 : 0 ≤ y) (el0 : 0 ≤ el) (G0 : 0 ≤ G) : x ≤ y + el + G + w := by
  rw [Int.min_def] at widened
  split at widened <;> omega

theorem sum_le {a x y el G w v : Int} (inside : a ≤ x) (whole : x ≤ y + el + G + w)
    (widened : w ≤ v) : a ≤ y + (el + G + v) := by omega

/-- A sync took no longer than `spanned` takes off its lower ends: the first
answer's own check spans it. -/
theorem stored_within {α : Type} {shift : Int → Int} {s : Take.Synced} {heard : List (Heard α)}
    {since : Nat} (ranged : Ranged unleapt) (a : Answers shift unleapt start stored s heard)
    (first : First unleapt start stored s.taken.moment heard since) :
    unleapt stored ≤ unleapt start + unseen heard s.taken.moment since := by
  obtain ⟨f, hf, _, _, counted, a6, a5, seen⟩ := first
  have valid := a.valid f hf
  obtain ⟨w, hw, _⟩ := Aged.aged_grows valid.1 valid.2.2 a.stamped (a.aged f hf)
  have unc : 0 ≤ f.sent.uncertainty + s.taken.moment.uncertainty := by
    have := valid.2.2
    have := a.stamped
    unfold Taken.Moment.Valid at *
    omega
  obtain ⟨fstill, eq⟩ := Taken.widening_some unc hw
  have flater := a.later f hf
  have e : Taken.elapsed f.sent s.taken.moment = since := by
    simp only [Taken.elapsed]; omega
  have fwithin := a5_within (m := (since : Int))
    (by omega) (by have := valid.2.2; have := a.stamped; unfold Taken.Moment.Valid at *; omega)
    (counted ▸ a5 fstill)
  have ahead := ahead_within (G := drift since) a6 (counted ▸ seen fstill)
    (by rw [e]; omega)
  have le := le_widest hf hw
  have nonneg : 0 ≤ drift (since : Int) := Int.le_trans (by omega) (drift_nonneg (by omega))
  have top : (unleapt stored : Int) ≤ u64Max := by have := (ranged stored).2; omega
  rw [e] at ahead
  have whole := whole_le ahead.2 eq top (Int.natCast_nonneg _) (Int.natCast_nonneg _) nonneg
  have widened : w ≤ (widest heard s.taken.moment : Int) := by omega
  have total : (unleapt stored : Int) ≤ unleapt start + (unseen heard s.taken.moment since : Int) := by
    unfold unseen
    rw [Int.natCast_add, Int.natCast_add, Int.toNat_of_nonneg nonneg]
    exact sum_le (Int.le_refl _) whole widened
  exact Int.ofNat_le.mp (by rwa [Int.natCast_add])

theorem Jump.shift_small (J : Jump) (R : Int) :
    -1000000000 ≤ J.shift R ∧ J.shift R ≤ 1000000000 := by
  have := J.step_small
  unfold Jump.shift
  split <;> omega

theorem earliestOf_le {s : Sample.Sample} {m : Taken.Moment} (valid : s.Valid) :
    (earliestOf s m : Int) ≤ max 0 (m.wall + s.offset - s.bound) := by
  have := valid.2.2.1
  unfold earliestOf middleOf
  omega

/-- A2 at a median of the replies' ends: an honest answer's end is no further
out than it, either way. -/
theorem honest_around {α : Type} {heard : List (Heard α)} {end' : Heard α → Nat}
    {ends : List (Nat × Bool)} (majority : heard.length < 2 * heard.countP (·.honest))
    (sorted : ends.Pairwise fun a b => a.1 ≤ b.1)
    (of : ends.Perm (heard.map fun h => (end' h, h.honest))) :
    (∃ x ∈ heard, x.honest = true ∧ median (ends.map (·.1)) ≤ end' x) ∧
      (∃ y ∈ heard, y.honest = true ∧ end' y ≤ median (ends.map (·.1))) := by
  have most : ends.length < 2 * ends.countP (·.2) := by
    rw [of.length_eq, of.countP_eq]
    simpa [List.countP_map, Function.comp_def] using majority
  obtain ⟨⟨x, hx, xh, above⟩, ⟨y, hy, yh, below⟩⟩ := median_within sorted most
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (of.mem_iff.mp hx)
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (of.mem_iff.mp hy)
  exact ⟨⟨u, hu, xh, above⟩, ⟨v, hv, yh, below⟩⟩

/-- A sync's `begun` is past actual time as it began by no more than a second. -/
theorem begun_le (ranged : Ranged unleapt) (h : Sync J unleapt q φ phys start stored s) :
    s.begun ≤ unleapt start + 1000000000 := by
  obtain ⟨α, heard, lows, highs, since, a, sorted, _, lowsOf, _, begun, _, first, _⟩ := h.answers
  obtain ⟨⟨x, hx, honest, le⟩, _⟩ := honest_around a.majority sorted lowsOf
  obtain ⟨c⟩ := a.correct x hx honest
  have valid := a.valid x hx
  obtain ⟨_, low, _⟩ := correct_reaches c valid.2.2
  have within := stored_within ranged a first
  have lowEnd := earliestOf_le (m := x.sent) valid.1
  have := J.shift_small c.R3
  have := c.replied
  have := c.counted.1
  have := c.t1
  have second := second_eq
  rw [begun]
  unfold spannedBegun
  omega

/-- A sync's `begun` is within a month of actual time as it began: the wire
fields bound an honest answer's width. -/
theorem le_begun (h : Sync J unleapt q φ phys start stored s)
    (steady : Guarantees.Steady unleapt) (ranged : Ranged unleapt) :
    unleapt start ≤ s.begun + 24 * Leap.day := by
  obtain ⟨α, heard, lows, highs, since, a, sorted, _, lowsOf, _, begun, _, _, prompt⟩ := h.answers
  obtain ⟨_, x, hx, honest, le⟩ := honest_around a.majority sorted lowsOf
  obtain ⟨c⟩ := a.correct x hx honest
  have valid := a.valid x hx
  have low := correct_low c valid.2.2
  have early := steady start x.inst (a.instants x hx).1
  have late := steady x.inst stored (a.instants x hx).2
  have top : (unleapt stored : Int) + 1000000000 ≤ u64Max := (ranged stored).2
  have took := c.counted
  have day : Leap.day = 86400000000000 := by decide
  have floor : (unleapt x.inst : Int) - (unleapt stored - unleapt x.inst) - Leap.day -
      199000000000000 ≤ earliestOf x.s0 x.sent := by
    have s2 := J.shift_small c.R2
    have s3 := J.shift_small c.R3
    have := c.order
    have := c.t1
    have bounded : min (u64Max - x.s0.bound) (x.sent.wall + x.s0.offset - x.s0.bound) ≤
        (earliestOf x.s0 x.sent : Int) := by
      have := valid.1.2.2.1
      unfold earliestOf middleOf
      omega
    omega
  have second := second_eq
  rw [begun]
  unfold spannedBegun
  omega

/-- Only a sync begun past the leap clears it. -/
theorem sync_clears (ranged : Ranged unleapt)
    (real : Leap.second ≤ J.monthEnd) (h : Sync J unleapt q φ phys start stored s) {l : Leaps}
    {c : Across.Second} (judged : cleared l s.begun = some c) (month : c.monthEnd = J.monthEnd) :
    J.Past unleapt start := by
  obtain ⟨α, heard, lows, highs, since, a, sorted, _, lowsOf, _, begun, _, first', _⟩ := h.answers
  have past := cleared_passed judged
  rw [month, begun] at past
  obtain ⟨⟨x, hx, honest, le⟩, _⟩ := honest_around a.majority sorted lowsOf
  obtain ⟨c'⟩ := a.correct x hx honest
  have valid := a.valid x hx
  obtain ⟨_, low, _⟩ := correct_reaches c' valid.2.2
  have within := stored_within ranged a first'
  have lowEnd := earliestOf_le (m := x.sent) valid.1
  have replied := c'.replied
  have took := c'.counted.1
  have t1 := c'.t1
  have second := second_eq
  unfold spannedBegun at past
  generalize unseen heard s.taken.moment since = n at *
  have big : (J.monthEnd : Int) + 1000000000 ≤ unleapt start + J.shift c'.R3 := by omega
  have key : (J.at : Int) ≤ unleapt start ∧
      (J.monthEnd : Int) ≤ unleapt start + J.step := by
    unfold Jump.shift Jump.at leapsAt Jump.step at *
    cases hd : J.deleted <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at * <;>
      split at big <;> omega
  have after : J.at ≤ unleapt start := by omega
  refine ⟨after, ?_⟩
  have := J.actual_after real after
  omega

/-- A sync taken while the leap stays pending stored its sample before it. -/
theorem sync_stored_before (ranged : Ranged unleapt)
    (real : Leap.second ≤ J.monthEnd) (h : Sync J unleapt q φ phys start stored s) {l l' : Leaps}
    {c : Across.Second} {d : Option Across.Second}
    (judged : judge l s.announced s.begun s.ended = .ok (l', d))
    (pending : l'.pending = some c) (month : c.monthEnd = J.monthEnd) :
    unleapt stored < J.at := by
  refine Nat.lt_of_not_le fun late => ?_
  obtain ⟨α, heard, lows, highs, since, a, _, sorted, _, highsOf, _, ended, _, _⟩ := h.answers
  obtain ⟨_, x, hx, honest, le⟩ := honest_around a.majority sorted highsOf
  obtain ⟨c'⟩ := a.correct x hx honest
  have valid := a.valid x hx
  obtain ⟨_, _, high⟩ := correct_reaches c' valid.2.2
  have down : ∀ R, min 0 J.step ≤ J.shift R := by
    intro R; unfold Jump.shift; split <;> omega
  have up := Aged.aged_upper (e := -(min 0 J.step)) valid.1 valid.2.2 a.stamped (a.later x hx) c'.a6
    c'.a5 c'.seen (by have := a.fits; have := J.step_small; omega)
    (by have := c'.order; have := down c'.R2; have := c'.t1; omega) (a.aged x hx)
  have highEnd : min u64Max (s.taken.moment.wall + x.s1.offset + x.s1.bound) ≤
      (latestOf x.s1 s.taken.moment : Int) := by
    have := valid.2.1.2.2.1
    unfold latestOf middleOf
    omega
  have held : unleapt stored ≤ latestOf x.s1 s.taken.moment ∨
      Across.actual J.deleted J.monthEnd unleapt stored ≤ latestOf x.s1 s.taken.moment := by
    have after := J.actual_after real late
    have := (ranged stored).2
    unfold Jump.actual at after
    have := J.step_small
    omega
  rw [← ended] at le
  have := taken_before_the_leap judged pending month le held
  exact absurd this (Nat.not_lt.mpr late)

/-! ### The phases of a clock -/

/-- The kinds pending or announced include the leap's. -/
def Covers (J : Jump) (k : Kinds) : Prop :=
  k = .either ∨ k = if J.deleted then .deleted else .inserted

def Notes (J : Jump) (x : Option Across.Second) : Prop :=
  ∃ c, x = some c ∧ c.monthEnd = J.monthEnd ∧ Covers J c.kinds

/-- A sync that hasn't begun past the month's end notes no other month's leap
over this one. -/
def SameMonth (J : Jump) (s : Take.Synced) : Prop :=
  ∀ c, s.announced = some c → s.begun < J.monthEnd → c.monthEnd = J.monthEnd

theorem month_long (k : Nat) : monthStart k + 28 ≤ monthStart (k + 1) := by
  rw [monthStart]
  unfold monthLength
  split
  · split <;> omega
  · split <;> omega

/-- `end_of_month` of any time in the 28 days before a month's end is that
end. -/
theorem same_month {m n : Nat} (ends : ∃ k, m = monthStart (k + 1) * Leap.day) (before : n < m)
    (near : m ≤ n + 28 * Leap.day) : endOfMonth n = m := by
  obtain ⟨k, rfl⟩ := ends
  obtain ⟨j, lo, hi, result⟩ := endOfMonth_next_start n
  have pos : 0 < Leap.day := by decide
  have long := Nat.mul_le_mul_right Leap.day (month_long k)
  rw [Nat.add_mul] at long
  have first : monthStart k * Leap.day ≤ n := by omega
  have jk : j = k := by
    have a : monthStart j * Leap.day < monthStart (k + 1) * Leap.day := by omega
    have b : monthStart k * Leap.day < monthStart (j + 1) * Leap.day := by omega
    have a := Nat.lt_of_mul_lt_mul_right a
    have b := Nat.lt_of_mul_lt_mul_right b
    refine Nat.le_antisymm (Nat.le_of_not_lt fun h => ?_) (Nat.le_of_not_lt fun h => ?_)
    · have := monthStart_mono (a := k + 1) (b := j) (by omega); omega
    · have := monthStart_mono (a := j + 1) (b := k) (by omega); omega
  rw [result, jk]

/-- Syncs from within two days of the leap's month end: those that may follow
one that noted it. -/
def Near (J : Jump) (unleapt : Nat → Nat) (es : List Event) : Prop :=
  ∀ a b s, Event.sync a b s ∈ es → J.monthEnd ≤ unleapt a + 2 * Leap.day

theorem step_mem_unixSteps {k : Kinds} (h : Covers J k) : J.step ∈ unixSteps k := by
  unfold Covers at h
  unfold Jump.step unixSteps nanosPerSecond
  cases hd : J.deleted <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
    rcases h with rfl | rfl <;> decide

theorem joined_notes {a : Across.Second} {other : Option Across.Second} {passed : Option Nat}
    (month : a.monthEnd = J.monthEnd) (kinds : Covers J a.kinds) (fresh : passed ≠ some J.monthEnd) :
    Notes J ((joinedWith (some a) other).filter fun s => passed != some s.monthEnd) := by
  obtain ⟨b, hb, bm, bk⟩ : ∃ b, joinedWith (some a) other = some b ∧ b.monthEnd = J.monthEnd ∧
      Covers J b.kinds := by
    cases other with
    | none => exact ⟨a, rfl, month, kinds⟩
    | some p =>
      refine ⟨a.joined p, rfl, ?_, ?_⟩
      · unfold Across.Second.joined; split <;> exact month
      · unfold Across.Second.joined
        split
        · dsimp only
          split
          · exact kinds
          · exact .inl rfl
        · exact kinds
  refine ⟨b, ?_, bm, bk⟩
  rw [hb, Option.filter_some, ite_eq_left (by rw [bm]; simpa using fresh)]

/-- A leap pending stays pending through a sync that doesn't clear it. -/
theorem keeps_notes {l : Leaps} {announced : Option Across.Second} {begun : Nat}
    (noted : Notes J l.pending) (fresh : l.passed ≠ some J.monthEnd) (kept : cleared l begun = none)
    (month : ∀ a, announced = some a → a.monthEnd = J.monthEnd) :
    Notes J (next l announced begun).pending ∧ (next l announced begun).passed = l.passed := by
  obtain ⟨p, hp, pm, pk⟩ := noted
  have passed : (next l announced begun).passed = l.passed := by simp [next, kept]
  refine ⟨?_, passed⟩
  have filtered : l.pending.filter (fun _ => (cleared l begun).isNone) = some p := by
    simp [hp, kept]
  have old : ((cleared l begun).map (·.monthEnd)).or l.passed = l.passed := by simp [kept]
  simp only [next, filtered, old]
  cases announced with
  | none =>
    refine ⟨p, ?_, pm, pk⟩
    simp only [joinedWith, Option.none_or]
    rw [Option.filter_some, ite_eq_left (by rw [pm]; simpa using fresh)]
  | some a =>
    have am := month a rfl
    refine ⟨a.joined p, ?_, ?_, ?_⟩
    · have : (a.joined p).monthEnd = J.monthEnd := by
        unfold Across.Second.joined; split <;> exact am
      simp only [joinedWith]
      rw [Option.filter_some, ite_eq_left (by rw [this]; simpa using fresh)]
    · unfold Across.Second.joined; split <;> exact am
    · unfold Across.Second.joined
      rw [ite_eq_left (by omega)]
      dsimp only
      split
      · rename_i same
        unfold Covers
        rw [same]
        exact pk
      · exact .inl rfl

def Early (J : Jump) (q : Int) (φ phys : Taken.Taken → Int) (w : Window) : Prop :=
  (∀ t ∈ w.samples, phys t < J.at ∧ Good q φ phys 0 t) ∧ w.leaps.passed ≠ some J.monthEnd

def Late (J : Jump) (q : Int) (φ phys : Taken.Taken → Int) (w : Window) : Prop :=
  ∀ t ∈ w.samples, Good q φ phys J.step t

def LeapAt (J : Jump) (unleapt : Nat → Nat) (q : Int) (φ phys : Taken.Taken → Int) : Event → Prop
  | .sync start stored s => Sync J unleapt q φ phys start stored s
  | .read _ _ => True

structure World (J : Jump) (unleapt : Nat → Nat) (q : Int) : Prop where
  steady : Guarantees.Steady unleapt
  ranged : Ranged unleapt
  real : Leap.second ≤ J.monthEnd
  monthly : (∃ k, J.monthEnd = monthStart (k + 1) * Leap.day) ∧ J.monthEnd ≤ 18446744073709551615
  fine : 0 < q

theorem same_month_of_near {start stored : Nat} {s : Take.Synced} (W : World J unleapt q)
    (sync : Sync J unleapt q φ phys start stored s)
    (near : J.monthEnd ≤ unleapt start + 2 * Leap.day) : SameMonth J s := by
  intro c hc before
  have low := le_begun sync W.steady W.ranged
  have day : Leap.day = 86400000000000 := by decide
  rw [(sync.announced c hc).1]
  unfold monthEndOf
  rw [same_month W.monthly.1 before (by omega)]
  have := W.monthly.2
  omega

/-- Only a sync that announces a month's leap notes it where it wasn't. -/
theorem noted_from {l : Leaps} {announced : Option Across.Second} {begun : Nat}
    (noted : Notes J (next l announced begun).pending) :
    (∃ c, announced = some c ∧ c.monthEnd = J.monthEnd) ∨ Notes J l.pending := by
  obtain ⟨c, hc, month, kinds⟩ := noted
  simp only [next] at hc
  obtain ⟨joined, _⟩ := Option.filter_eq_some_iff.mp hc
  cases announced with
  | none =>
    refine .inr ⟨c, ?_, month, kinds⟩
    simp only [joinedWith, Option.none_or] at joined
    exact (Option.filter_eq_some_iff.mp joined).1
  | some a =>
    refine .inl ⟨a, rfl, ?_⟩
    cases h : l.pending.filter fun _ => (cleared l begun).isNone with
    | none =>
      rw [h] at joined
      cases joined
      exact month
    | some p =>
      rw [h] at joined
      cases joined
      rw [← month]
      unfold Across.Second.joined
      split <;> rfl

/-- A sync that notes the leap began within two days of its month's end, and so
does every sync after it. -/
theorem near_after {start stored : Nat} {s : Take.Synced} {rest : List Event}
    (W : World J unleapt q) (sync : Sync J unleapt q φ phys start stored s)
    (announced : ∃ c, s.announced = some c ∧ c.monthEnd = J.monthEnd) (sane : start ≤ stored)
    (later : ∀ e ∈ rest, stored ≤ e.first) : Near J unleapt rest := by
  intro a b s' mem
  obtain ⟨c, hc, month⟩ := announced
  have := (sync.announced c hc).2
  have := begun_le W.ranged sync
  have le : stored ≤ a := later _ mem
  have := W.steady start a (Nat.le_trans sane le)
  have day : Leap.day = 86400000000000 := by decide
  omega

theorem late_raws {es : List Event} {w : Window} (W : World J unleapt q)
    (late : Late J q φ phys w) (assumed : Along (AssumedAt unleapt q φ phys) w es)
    (syncs : ∀ e ∈ es, LeapAt J unleapt q φ phys e) (sane : ∀ e ∈ es, e.Sane)
    (past : ∀ e ∈ es, J.Past unleapt e.first) :
    ∀ x ∈ raws w es, Sided J.deleted J.monthEnd unleapt x := by
  induction es generalizing w with
  | nil => simp [raws]
  | cons e rest ih =>
    obtain ⟨here, tail⟩ := assumed
    have s' := fun x hx => syncs x (List.mem_cons_of_mem _ hx)
    have sane' := fun x hx => sane x (List.mem_cons_of_mem _ hx)
    have past' := fun x hx => past x (List.mem_cons_of_mem _ hx)
    have now := past e List.mem_cons_self
    cases e with
    | sync start stored s =>
      refine ih (take_good late ?_) tail s' sane' past'
      exact sync_after W.ranged W.steady (syncs _ List.mem_cons_self) now.1
    | read m p =>
      have later := ih late tail s' sane' past'
      intro x hx
      rcases mem_raws_read.mp hx with ⟨r, hr, rfl⟩ | hx
      · have actual := J.actual_after W.real (show J.at ≤ unleapt p from now.1)
        have := (W.ranged p).1
        have := (W.ranged p).2
        have := J.step_small
        have held := reading_holds W.fine late here ⟨by omega, by omega⟩ hr
        have same : ((unleapt p : Int) + J.step).toNat = J.actual unleapt p := by omega
        rw [same] at held
        exact ⟨held, .inr ⟨now.1, fun i hi => (J.past_later W.steady now hi).2⟩⟩
      · exact later x hx

/-- A reading of a window from before the leap that is short of the month's last
second. -/
theorem early_reading {w : Window} {m : Taken.Moment} {p : Nat} {r : Span}
    (W : World J unleapt q) (early : ∀ t ∈ w.samples, phys t < J.at ∧ Good q φ phys 0 t)
    (assumed : Assumed unleapt q φ phys w m p) (read : w.read m = some r)
    (short : r.latest < J.monthEnd - Leap.second) :
    Sided J.deleted J.monthEnd unleapt (r, p) := by
  have := (W.ranged p).2
  have held := reading_holds W.fine (fun t ht => (early t ht).2) assumed ⟨by omega, by omega⟩ read
  rw [Int.add_zero, Int.toNat_natCast] at held
  exact ⟨(short_of_the_last_second held short).2, .inl short⟩

theorem pending_short {w : Window} {m : Taken.Moment} {r : Span} (noted : Notes J w.leaps.pending)
    (read : w.read m = some r) : r.latest < J.monthEnd - Leap.second := by
  have not := now_not_past read
  obtain ⟨c, hc, month, _⟩ := noted
  have : ¬w.leaps.mayBePast r.latest := by simpa using not
  refine Nat.lt_of_not_le fun le => this ⟨c, hc, ?_⟩
  unfold Across.Second.lastSecond
  omega

/-- With the leap pending, every reading is from before it, until a sync begun
past it restarts the window. -/
theorem pending_raws {es : List Event} {w : Window} (W : World J unleapt q)
    (early : Early J q φ phys w) (noted : Notes J w.leaps.pending)
    (assumed : Along (AssumedAt unleapt q φ phys) w es)
    (syncs : ∀ e ∈ es, LeapAt J unleapt q φ phys e) (order : Ordered es)
    (near : Near J unleapt es) :
    ∀ x ∈ raws w es, Sided J.deleted J.monthEnd unleapt x := by
  induction es generalizing w with
  | nil => simp [raws]
  | cons e rest ih =>
    obtain ⟨here, tail⟩ := assumed
    have s' := fun x hx => syncs x (List.mem_cons_of_mem _ hx)
    obtain ⟨head, pairs⟩ := List.pairwise_cons.mp order.pairwise
    have order' : Ordered rest := ⟨pairs, fun x hx => order.sane x (List.mem_cons_of_mem _ hx)⟩
    have near' : Near J unleapt rest := fun a b s h => near a b s (List.mem_cons_of_mem _ h)
    cases e with
    | read m p =>
      have later := ih early noted tail s' order' near'
      intro x hx
      rcases mem_raws_read.mp hx with ⟨r, hr, rfl⟩ | hx
      · exact early_reading W early.1 here hr (pending_short noted hr)
      · exact later x hx
    | sync start stored s =>
      have sync := syncs _ List.mem_cons_self
      have sane : start ≤ stored := order.sane _ List.mem_cons_self
      have month := same_month_of_near W sync (near start stored s List.mem_cons_self)
      show ∀ x ∈ raws (take w s).1 rest, _
      have go : ∀ w', (take w s).1 = w' → Early J q φ phys w' → Notes J w'.leaps.pending →
          ∀ x ∈ raws (take w s).1 rest, Sided J.deleted J.monthEnd unleapt x := by
        intro w' eq e n
        have tail' : Along (AssumedAt unleapt q φ phys) w' rest := eq ▸ tail
        rw [eq]
        exact ih e n tail' s' order' near'
      have stays : ∀ l', cleared w.leaps s.begun = none → l' = next w.leaps s.announced s.begun →
          Notes J l'.pending ∧ l'.passed ≠ some J.monthEnd := by
        intro l' none eq
        have begun : s.begun < J.monthEnd := by
          obtain ⟨c, hc, m, _⟩ := noted
          refine Nat.lt_of_not_le fun le => ?_
          have : cleared w.leaps s.begun = some c := by
            unfold cleared
            rw [hc, Option.filter_some, ite_eq_left (by simpa [m] using le)]
          rw [none] at this
          cases this
        have := keeps_notes (begun := s.begun) noted early.2 none (fun a ha => month a ha begun)
        rw [eq]
        exact ⟨this.1, by rw [this.2]; exact early.2⟩
      cases judged : judge w.leaps s.announced s.begun s.ended with
      | error kept =>
        have both : Notes J kept.pending ∧ kept.passed ≠ some J.monthEnd := by
          rcases judge_error judged with ⟨none, eq⟩ | ⟨_, eq⟩
          · exact stays kept none eq
          · exact eq ▸ ⟨noted, early.2⟩
        refine go { w with leaps := kept } (by simp only [take, judged]) ⟨early.1, both.2⟩ both.1
      | ok out =>
        obtain ⟨l', c⟩ := out
        cases hr : range s.taken s.taken.moment w.drift with
        | none => exact go w (by simp only [take, judged, hr]) early noted
        | some ours =>
          have ok := judge_ok judged
          cases c with
          | none =>
            have := stays l' ok.2.1.symm ok.1
            have before := sync_stored_before W.ranged W.real sync judged
              (c := this.1.choose) this.1.choose_spec.1 this.1.choose_spec.2.1
            have fresh : phys s.taken < J.at ∧ Good q φ phys 0 s.taken :=
              ⟨by rw [sync.phys]; omega, sync_before sync before⟩
            have leaps := take_leaps judged hr
            exact go _ rfl ⟨take_good early.1 fresh, by rw [leaps]; exact this.2⟩
              (by rw [leaps]; exact this.1)
          | some cl =>
            have pend : w.leaps.pending = some cl :=
              (Option.filter_eq_some_iff.mp (show cleared w.leaps s.begun = some cl from
                ok.2.1.symm)).1
            obtain ⟨p, hp, month', kinds⟩ := noted
            rw [hp] at pend
            obtain rfl : p = cl := Option.some.inj pend
            have past := sync_clears W.ranged W.real sync ok.2.1.symm month'
            have new := sync_after W.ranged W.steady sync past.1
            have moved : w.moved s.taken ours (some p) = true := by
              have old := earlier_holds W.fine (fun t ht => (early.1 t ht).2) here
                (by have := (W.ranged stored).2; omega)
              have own := own_range (τ := (unleapt stored : Int) + J.step) here.1
                (drift_baseline w) (by rw [← sync.phys]; exact new.held) hr
              unfold Window.moved
              rw [Option.any_some, List.any_eq_true]
              refine ⟨J.step, step_mem_unixSteps kinds, ?_⟩
              unfold agrees
              rw [Option.isSome_iff_ne_none]
              exact moved_after_the_leap old own
            have restarted : (take w s).1 = ⟨[], s.taken, l'⟩ := by
              simp only [take, judged, hr, Window.next, moved, Bool.true_or, ↓reduceIte]
            have late : Late J q φ phys (take w s).1 := by
              rw [restarted]
              intro t ht
              simp only [Window.samples, window, List.nil_append, List.mem_singleton] at ht
              exact ht ▸ new
            refine late_raws W late tail s' order'.sane fun e he => ?_
            have le : stored ≤ e.first := head e he
            exact J.past_later W.steady past (Nat.le_trans sane le)

/-- A sync begun before the leap, at a clock that hasn't heard of it, leaves
the window from before it. -/
theorem early_take {w : Window} {start stored : Nat} {s : Take.Synced}
    (early : Early J q φ phys w) (sync : Sync J unleapt q φ phys start stored s)
    (known : ¬Notes J w.leaps.pending)
    (notYet : ∀ {c}, cleared w.leaps s.begun = some c → c.monthEnd ≠ J.monthEnd)
    (before : ∀ l c, judge w.leaps s.announced s.begun s.ended = .ok (l, c) →
      (take w s).1.leaps = l → unleapt stored < J.at) :
    Early J q φ phys (take w s).1 ∧ (Notes J (take w s).1.leaps.pending →
      ∃ c, s.announced = some c ∧ c.monthEnd = J.monthEnd) := by
  have passed : (next w.leaps s.announced s.begun).passed ≠ some J.monthEnd := by
    show ((cleared w.leaps s.begun).map (·.monthEnd)).or w.leaps.passed ≠ _
    cases h : cleared w.leaps s.begun with
    | none => simpa using early.2
    | some c => simpa using notYet h
  have told : Notes J (next w.leaps s.announced s.begun).pending →
      ∃ c, s.announced = some c ∧ c.monthEnd = J.monthEnd :=
    fun n => (noted_from n).resolve_right known
  cases judged : judge w.leaps s.announced s.begun s.ended with
  | error kept =>
    have eq : (take w s).1 = { w with leaps := kept } := by simp only [take, judged]
    rw [eq]
    rcases judge_error judged with ⟨_, el⟩ | ⟨_, el⟩
    · subst el
      exact ⟨⟨early.1, passed⟩, told⟩
    · subst el
      exact ⟨early, fun n => absurd n known⟩
  | ok out =>
    obtain ⟨l, c⟩ := out
    have ok := judge_ok judged
    cases hr : range s.taken s.taken.moment w.drift with
    | none =>
      have eq : (take w s).1 = w := by simp only [take, judged, hr]
      rw [eq]
      exact ⟨early, fun n => absurd n known⟩
    | some ours =>
      have leaps := take_leaps judged hr
      have stored' := before l c judged leaps
      have fresh : phys s.taken < J.at ∧ Good q φ phys 0 s.taken :=
        ⟨by rw [sync.phys]; omega, sync_before sync stored'⟩
      exact ⟨⟨take_good early.1 fresh, by rw [leaps, ok.1]; exact passed⟩,
        fun n => told (ok.1 ▸ leaps ▸ n)⟩

/-- Before the clock hears of the leap, its readings are short of the month's
last second, as A7 asks, and the sync `a` it has heard by began before the
leap. -/
theorem early_raws {pre post : List Event} {w : Window} {aStart aStored : Nat} {a : Take.Synced}
    (W : World J unleapt q) (early : Early J q φ phys w)
    (assumed : Along (AssumedAt unleapt q φ phys) w (pre ++ .sync aStart aStored a :: post))
    (syncs : ∀ e ∈ pre ++ .sync aStart aStored a :: post, LeapAt J unleapt q φ phys e)
    (order : Ordered (pre ++ .sync aStart aStored a :: post))
    (near : Notes J w.leaps.pending → Near J unleapt (pre ++ .sync aStart aStored a :: post))
    (noted : Notes J (run w (pre ++ [.sync aStart aStored a])).leaps.pending)
    (begins : unleapt aStart < J.at)
    (short : ∀ x ∈ raws w pre, x.1.latest < J.monthEnd - Leap.second) :
    ∀ x ∈ raws w (pre ++ .sync aStart aStored a :: post), Sided J.deleted J.monthEnd unleapt x := by
  have notYet : ∀ {start stored : Nat} {s : Take.Synced} {l : Leaps} {c : Across.Second},
      Sync J unleapt q φ phys start stored s → unleapt start < J.at →
      cleared l s.begun = some c → c.monthEnd ≠ J.monthEnd := by
    intro start stored s l c sync before judged month
    have := (sync_clears W.ranged W.real sync judged month).1
    omega
  induction pre generalizing w with
  | nil =>
    by_cases known : Notes J w.leaps.pending
    · exact pending_raws W early known assumed syncs order (near known)
    obtain ⟨here, tail⟩ := assumed
    have sync := syncs _ List.mem_cons_self
    have s' := fun x hx => syncs x (List.mem_cons_of_mem _ hx)
    obtain ⟨head, pairs⟩ := List.pairwise_cons.mp order.pairwise
    have order' : Ordered post := ⟨pairs, fun x hx => order.sane x (List.mem_cons_of_mem _ hx)⟩
    have sane : aStart ≤ aStored := order.sane _ List.mem_cons_self
    show ∀ x ∈ raws (take w a).1 post, _
    change Notes J (take w a).1.leaps.pending at noted
    have after := early_take early sync known (fun hx => notYet sync begins hx)
      fun l c judged leaps => by
        rw [leaps] at noted
        exact sync_stored_before W.ranged W.real sync judged (c := noted.choose)
          noted.choose_spec.1 noted.choose_spec.2.1
    exact pending_raws W after.1 noted tail s' order' (near_after W sync (after.2 noted) sane head)
  | cons e rest ih =>
    by_cases known : Notes J w.leaps.pending
    · exact pending_raws W early known assumed syncs order (near known)
    obtain ⟨here, tail⟩ := assumed
    have s' := fun x hx => syncs x (List.mem_cons_of_mem _ hx)
    obtain ⟨head, pairs⟩ := List.pairwise_cons.mp order.pairwise
    have order' : Ordered (rest ++ .sync aStart aStored a :: post) :=
      ⟨pairs, fun x hx => order.sane x (List.mem_cons_of_mem _ hx)⟩
    cases e with
    | read m p =>
      have later := ih early tail s' order'
        (fun n a b s h => near n a b s (List.mem_cons_of_mem _ h)) noted
        fun x hx => short x (mem_raws_read.mpr (.inr hx))
      intro x hx
      rcases mem_raws_read.mp hx with ⟨r, hr, rfl⟩ | hx
      · exact early_reading W early.1 here hr (short (r, p) (mem_raws_read.mpr (.inl ⟨r, hr, rfl⟩)))
      · exact later x hx
    | sync start stored s =>
      have sync := syncs _ List.mem_cons_self
      have le : stored ≤ aStart :=
        head (.sync aStart aStored a) (List.mem_append_right _ List.mem_cons_self)
      have sane : start ≤ stored := order.sane _ List.mem_cons_self
      have before : unleapt stored < J.at := by
        have := W.steady _ _ le; omega
      have startBefore : unleapt start < J.at := by
        have := W.steady _ _ sane; omega
      have after := early_take early sync known (fun hx => notYet sync startBefore hx)
        fun _ _ _ _ => before
      exact ih after.1 tail s' order' (fun n => near_after W sync (after.2 n) sane head) noted short

/-- A clock that hasn't heard of the leap, read only before it: a sync stored
after it has no reading left to answer. -/
theorem unheard_raws {es : List Event} {w : Window} (W : World J unleapt q)
    (early : ∀ t ∈ w.samples, phys t < J.at ∧ Good q φ phys 0 t)
    (assumed : Along (AssumedAt unleapt q φ phys) w es)
    (syncs : ∀ e ∈ es, LeapAt J unleapt q φ phys e) (order : Ordered es)
    (reads : ∀ x ∈ raws w es, unleapt x.2 < J.at ∧ x.1.latest < J.monthEnd - Leap.second) :
    ∀ x ∈ raws w es, Sided J.deleted J.monthEnd unleapt x := by
  induction es generalizing w with
  | nil => simp [raws]
  | cons e rest ih =>
    obtain ⟨here, tail⟩ := assumed
    have s' := fun x hx => syncs x (List.mem_cons_of_mem _ hx)
    obtain ⟨head, pairs⟩ := List.pairwise_cons.mp order.pairwise
    have order' : Ordered rest := ⟨pairs, fun x hx => order.sane x (List.mem_cons_of_mem _ hx)⟩
    cases e with
    | read m p =>
      have later := ih early tail s' order' fun x hx => reads x (mem_raws_read.mpr (.inr hx))
      intro x hx
      rcases mem_raws_read.mp hx with ⟨r, hr, rfl⟩ | hx
      · exact early_reading W early here hr
          (reads (r, p) (mem_raws_read.mpr (.inl ⟨r, hr, rfl⟩))).2
      · exact later x hx
    | sync start stored s =>
      have sync := syncs _ List.mem_cons_self
      by_cases before : unleapt stored < J.at
      · have fresh : phys s.taken < J.at ∧ Good q φ phys 0 s.taken :=
          ⟨by rw [sync.phys]; omega, sync_before sync before⟩
        exact ih (take_good early fresh) tail s' order' reads
      · intro x hx
        obtain ⟨m, hm⟩ := raws_instants (show x ∈ raws (take w s).1 rest from hx)
        have := W.steady _ _ (show stored ≤ x.2 from head _ hm)
        have := (reads x hx).1
        omega

/-! ## A clock -/

/-- A clock's history: the sync it was built by, and what it did under its
lock after. -/
structure History where
  start : Nat
  stored : Nat
  build : Take.Synced
  events : List Event

def History.all (h : History) : List Event := .sync h.start h.stored h.build :: h.events

/-- The history of a clock that was built, as `w` at first: its events in the
order the lock gives them, and each read of the window resting on A5, A6 and
A11. -/
structure Ran (unleapt : Nat → Nat) (q : Int) (φ phys : Taken.Taken → Int) (h : History)
    (w : Window) : Prop where
  built : taking h.build = some w
  order : Ordered h.all
  assumed : Along (AssumedAt unleapt q φ phys) w h.events

def History.clock (h : History) (w : Window) : Guarantees.Clock := Floor.clockOf (raws w h.events)

theorem taking_window {s : Take.Synced} {w : Window} (h : taking s = some w) :
    ∃ l, judge ⟨none, none⟩ s.announced s.begun s.ended = .ok (l, none) ∧ w = ⟨[], s.taken, l⟩ ∧
      l = next ⟨none, none⟩ s.announced s.begun := by
  unfold taking at h
  split at h
  · cases h
  · rename_i l c judged
    cases h
    have ok := judge_ok judged
    have none : c = none := by rw [ok.2.1]; rfl
    subst none
    exact ⟨l, judged, rfl, ok.1⟩

theorem sole {w : Window} {s : Take.Synced} {l : Leaps} {P : Taken.Taken → Prop}
    (eq : w = ⟨[], s.taken, l⟩) (h : P s.taken) : ∀ t ∈ w.samples, P t := by
  intro t ht
  subst eq
  simp only [Window.samples, window, List.nil_append, List.mem_singleton] at ht
  exact ht ▸ h

/-- What the proofs ask of A7, and no more than it says: a sync may still hear
of the leap in the month's last second. The clock was built past the month's end, or built noting the leap, or
had it noted by a sync `a` that began before the leap, with every reading
before that short of the last second, or was read only before the leap and
short of that second. -/
inductive Knows (J : Jump) (unleapt : Nat → Nat) (w : Window) (h : History) : Prop where
  | builtAfter (past : J.Past unleapt h.start)
  | atBuild (noted : Notes J w.leaps.pending)
  | later (pre post : List Event) (aStart aStored : Nat) (a : Take.Synced)
      (split : h.events = pre ++ .sync aStart aStored a :: post)
      (noted : Notes J (run w (pre ++ [.sync aStart aStored a])).leaps.pending)
      (begins : unleapt aStart < J.at)
      (short : ∀ x ∈ raws w pre, x.1.latest < J.monthEnd - Leap.second)
  | never (reads : ∀ x ∈ raws w h.events,
      unleapt x.2 < J.at ∧ x.1.latest < J.monthEnd - Leap.second)

theorem leap_raws {h : History} {w : Window} (W : World J unleapt q)
    (ran : Ran unleapt q φ phys h w) (syncs : ∀ e ∈ h.all, LeapAt J unleapt q φ phys e)
    (a7 : Knows J unleapt w h) : ∀ x ∈ raws w h.events, Sided J.deleted J.monthEnd unleapt x := by
  have build : Sync J unleapt q φ phys h.start h.stored h.build := syncs _ List.mem_cons_self
  have rest : ∀ e ∈ h.events, LeapAt J unleapt q φ phys e :=
    fun e he => syncs e (List.mem_cons_of_mem _ he)
  obtain ⟨head, pairs⟩ := List.pairwise_cons.mp ran.order.pairwise
  have order : Ordered h.events :=
    ⟨pairs, fun x hx => ran.order.sane x (List.mem_cons_of_mem _ hx)⟩
  have sane : h.start ≤ h.stored := ran.order.sane _ List.mem_cons_self
  obtain ⟨l, judged, eq, hl⟩ := taking_window ran.built
  have leaps : w.leaps = l := by rw [eq]
  have told : Notes J w.leaps.pending → Near J unleapt h.events := by
    intro noted
    rw [leaps, hl] at noted
    have said := (noted_from noted).resolve_right (fun ⟨_, hc, _⟩ => by cases hc)
    exact near_after W build said sane head
  have early : unleapt h.stored < J.at → Early J q φ phys w := fun before =>
    ⟨sole eq ⟨by rw [build.phys]; omega, sync_before build before⟩, by
      rw [leaps, hl]
      simp [next, cleared]⟩
  cases a7 with
  | builtAfter past =>
    refine late_raws W (sole eq (sync_after W.ranged W.steady build past.1)) ran.assumed rest
      order.sane fun e he => ?_
    have le : h.stored ≤ e.first := head e he
    exact J.past_later W.steady past (Nat.le_trans sane le)
  | atBuild noted =>
    have before := sync_stored_before W.ranged W.real build judged
      (c := noted.choose) (leaps ▸ noted.choose_spec.1) noted.choose_spec.2.1
    exact pending_raws W (early before) noted ran.assumed rest order (told noted)
  | later pre post aStart aStored a split noted begins short =>
    have le : h.stored ≤ aStart :=
      head (.sync aStart aStored a) (by rw [split]; exact List.mem_append_right _ List.mem_cons_self)
    have before : unleapt h.stored < J.at := by
      have := W.steady _ _ le; omega
    have assumed := ran.assumed
    rw [split] at assumed rest order told ⊢
    exact early_raws W (early before) assumed rest order told noted begins short
  | never reads =>
    by_cases before : unleapt h.stored < J.at
    · exact unheard_raws W (early before).1 ran.assumed rest order reads
    · intro x hx
      obtain ⟨m, hm⟩ := raws_instants hx
      have := W.steady _ _ (show h.stored ≤ x.2 from head _ hm)
      have := (reads x hx).1
      omega

/-! ## The guarantees -/

/-- A clock on the timescale `τ`, with the hypotheses of its history: a
smeared timescale or UTC with no leap, or UTC with one. -/
inductive Honest : (Nat → Nat) → History → Window → Prop where
  | smooth {unleapt : Nat → Nat} {q : Int} {φ phys : Taken.Taken → Int} {h : History} {w : Window}
      (fine : 0 < q) (steady : Guarantees.Steady unleapt)
      (nanos : ∀ i, (unleapt i : Int) ≤ u64Max) (ran : Ran unleapt q φ phys h w)
      (syncs : ∀ e ∈ h.all, SmoothAt unleapt q φ phys e) : Honest unleapt h w
  | leap {unleapt : Nat → Nat} {q : Int} {φ phys : Taken.Taken → Int} {h : History} {w : Window}
      (J : Jump) (world : World J unleapt q) (ran : Ran unleapt q φ phys h w)
      (syncs : ∀ e ∈ h.all, LeapAt J unleapt q φ phys e) (a7 : Knows J unleapt w h) :
      Honest (J.actual unleapt) h w

/-- What every reading of an honest clock keeps, whatever its floor raised. -/
theorem honest_calls {τ : Nat → Nat} {h : History} {w : Window} (a : Honest τ h w) {c : Call}
    (served : (h.clock w).calls c) : WellFormed c ∧ Stays τ c ∧ Unreached τ c := by
  cases a with
  | @smooth _ q φ phys _ _ fine steady nanos ran syncs =>
    obtain ⟨_, pairs⟩ := List.pairwise_cons.mp ran.order.pairwise
    have sorted := raws_sorted (w := w) pairs
    have build := syncs _ List.mem_cons_self
    obtain ⟨l, _, eq, _⟩ := taking_window ran.built
    have brackets := smooth_raws fine nanos (sole eq (smooth_good build)) ran.assumed
      (fun e he => syncs e (List.mem_cons_of_mem _ he))
    have honest : Floor.Honest τ 0 (raws w h.events) :=
      Floor.honest_of (sorted.imp Nat.le_of_lt)
        (fun x hx => ⟨brackets x hx, fun i hi => Nat.le_trans (brackets x hx).1 (steady _ _ hi)⟩)
        fun _ _ => Nat.zero_le _
    have all := Floor.honest_served honest served
    exact ⟨all.1, all.2, Unreached.of_steady steady all.2.bracketed⟩
  | leap J world ran syncs a7 =>
    obtain ⟨_, pairs⟩ := List.pairwise_cons.mp ran.order.pairwise
    have sorted := (raws_sorted (w := w) pairs).imp Nat.le_of_lt
    have sided := leap_raws world ran syncs a7
    have across := served_across world.steady sorted sided served
    have honest := honest_of_sided world.steady sorted sided (last := 0) (fun _ _ => Nat.zero_le _)
    exact ⟨(Floor.honest_served honest served).1, across.1, across.2⟩

/-- G1, on no assumption. -/
theorem ntp_well_formed {h : History} {w : Window} {c : Call} (served : (h.clock w).calls c) :
    WellFormed c := by
  obtain ⟨i, raw, p, hi, _, _, served⟩ := served
  exact Floor.peek_wellFormed (raws_wellFormed (List.mem_of_getElem? hi))
    (Floor.hold_ok served).1

/-- G15, on no assumption. -/
theorem ntp_capped {h : History} {w : Window} {c : Call} (served : (h.clock w).calls c) :
    c.reading.Capped := by
  obtain ⟨i, raw, p, hi, _, _, served⟩ := served
  exact Floor.peek_capped (raws_capped (List.mem_of_getElem? hi)) (Floor.hold_ok served).1

/-- A clock as `NtpClock::prime_with` builds it: `agree`'s sync of `answers`,
then `Sampled::taking`, then whatever is done under its lock. It assumes
nothing of the servers or of time: `valid` is the Rust types, `sorted` and
`perm` the sort `select` does, and `order` what the lock gives. -/
structure Primed {α : Type} (heed : List α → List α)
    (answers : List (Option (Sample.Sample × Option α))) (es : List Edge) (h : History)
    (w : Window) : Prop where
  agreed : agree heed answers es h.build.taken.moment = some h.build.taken
  built : taking h.build = some w
  valid : ∀ a ∈ answers.filterMap id, a.1.Valid
  sorted : es.Pairwise Edge.Le
  perm : es.Perm (edges (ranges (answers.filterMap id)))
  order : Ordered h.all

theorem Honest.order {τ : Nat → Nat} {h : History} {w : Window} (a : Honest τ h w) :
    Ordered h.all := by
  cases a with
  | smooth _ _ _ ran _ => exact ran.order
  | leap _ _ ran _ _ => exact ran.order

/-- G14, on no assumption: a clock that gives a reading was built by a sync
with a quorum, and took the reading's moment, during the call, no earlier than
that sync stored its sample. E31: a restart's clock has a history of its own,
so this holds of it anew. -/
theorem ntp_synced_before_reading {α : Type} {heed : List α → List α}
    {answers : List (Option (Sample.Sample × Option α))} {es : List Edge}
    {h : History} {w : Window} {c : Call} (primed : Primed heed answers es h w) (served : (h.clock w).calls c) :
    Quorum (answers.filterMap id) ∧ ∃ p, h.stored ≤ p ∧ c.inv ≤ p ∧ p ≤ c.ret := by
  refine ⟨agree_quorum primed.valid primed.sorted primed.perm primed.agreed, ?_⟩
  obtain ⟨i, raw, p, hi, inv, ret, _⟩ := served
  obtain ⟨m, read⟩ := raws_instants (List.mem_of_getElem? hi)
  exact ⟨p, (List.pairwise_cons.mp primed.order.pairwise).1 _ read, inv, ret⟩

/-- E7: nor does a wait resolve before that sync, whatever it waits on. -/
theorem ntp_synced_before_wait {α : Type} {heed : List α → List α}
    {answers : List (Option (Sample.Sample × Option α))} {es : List Edge}
    {h : History} {w : Window} {wt : Guarantees.Wait} (primed : Primed heed answers es h w) (waited : (h.clock w).waits wt) :
    Quorum (answers.filterMap id) ∧ h.stored ≤ wt.res := by
  have resolved := waits_resolved (k := h.clock w) waited
  obtain ⟨quorum, p, stored, _, ret⟩ := ntp_synced_before_reading primed resolved.1
  exact ⟨quorum, Nat.le_trans stored (Nat.le_trans ret resolved.2.1)⟩

/-- G2. -/
theorem ntp_bracketed {τ : Nat → Nat} {h : History} {w : Window} {c : Call} (a : Honest τ h w)
    (served : (h.clock w).calls c) : Bracketed τ c :=
  (honest_calls a served).2.1.bracketed

/-- G3, a moment before `earliest`. -/
theorem ntp_passed {τ : Nat → Nat} {h : History} {w : Window} {c : Call} {x : Nat}
    (a : Honest τ h w) (served : (h.clock w).calls c) (before : x < c.reading.earliest) :
    PassedFrom τ x c.ret :=
  passed (honest_calls a served).2.1 before

/-- G3, a moment past `latest`. -/
theorem ntp_not_yet {τ : Nat → Nat} {h : History} {w : Window} {c : Call} {x : Nat}
    (a : Honest τ h w) (served : (h.clock w).calls c) (after : c.reading.latest < x) :
    ∀ t, t ≤ c.inv → τ t < x :=
  not_yet (honest_calls a served).2.2 after

/-- G4. -/
theorem ntp_waited {τ : Nat → Nat} {h : History} {w : Window} {wt : Guarantees.Wait}
    (a : Honest τ h w) (waited : (h.clock w).waits wt) : PassedFrom τ wt.reading.latest wt.res :=
  have resolved := waits_resolved (k := h.clock w) waited
  waited_on (honest_calls a resolved.1).2.1 resolved

/-- G7, on no assumption but the order of the lock. -/
theorem ntp_keeps_earliest {h : History} {w : Window} (order : Ordered h.all) :
    KeepsEarliest (h.clock w) :=
  Floor.keeps_earliest (raws_locked (List.pairwise_cons.mp order.pairwise).2)

/-- G8, on no assumption but the order of the lock. -/
theorem ntp_passed_stays_passed {h : History} {w : Window} {wt : Guarantees.Wait} {c : Call}
    (order : Ordered h.all) (waited : (h.clock w).waits wt) (served : (h.clock w).calls c)
    (after : wt.res ≤ c.inv) : wt.reading.latest < c.reading.earliest :=
  Floor.waited_stays_passed (raws_locked (List.pairwise_cons.mp order.pairwise).2) waited served
    after

/-- G5: a wait on a reading `r` this clock gave. `calls n` is what the clock
answers on the loop's `n`th pass. `timer` is A10's `σ`, asked only of sleeps
no longer than `r`'s width, which G7 shows are all it makes. Across a deleted
leap second, a sleep's `σ` counts the second actual time skips. -/
theorem ntp_wait_progress {F : Type} {τ : Nat → Nat} {h : History} {w : Window} {given : Call}
    {σ : Nat} {calls : Nat → Polled F} (a : Honest τ h w) (gave : (h.clock w).calls given)
    (below : given.reading.latest < nanosMax)
    (served : ∀ n e, (calls n).result = .ok e → (h.clock w).calls ⟨(calls n).inv, (calls n).ret, e⟩)
    (later : ∀ n, given.ret ≤ (calls n).inv)
    (timer : ∀ n ns, sleeps given.reading (calls n).result = some ns →
      ns ≤ given.reading.latest - given.reading.earliest + 1 →
      τ (calls (n + 1)).ret ≤ τ (calls n).inv + ns + σ)
    (passing : ∃ n, given.reading.latest + 2 * maxBound + 1 < τ (calls n).inv) :
    ∃ n, wait given.reading ((List.range (n + 1)).map calls) = some (calls n) ∧
      (n = 0 ∨ ∃ m e, n = m + 1 ∧ (calls m).result = .ok e ∧
        e.earliest ≤ given.reading.latest ∧
        τ (calls n).ret ≤ given.reading.latest + (e.latest - e.earliest) + 1 + σ) := by
  refine wait_progress (V := 2 * maxBound + 1) below (fun n e ok => ?_) (fun n ns slept => ?_)
    (passing.imp fun _ h => by omega)
  · have read := served n e ok
    obtain ⟨t, inv, _, held, until_⟩ := (honest_calls a read).2.2
    have capped : (e.latest - e.earliest) / 2 ≤ maxBound := ntp_capped read
    exact ⟨until_ _ inv, by omega⟩
  · refine timer n ns slept ?_
    obtain ⟨e, ok, _⟩ := sleeps_isSome.mp (by rw [slept]; rfl : (sleeps _ _).isSome)
    have floor : given.reading.earliest ≤ e.earliest :=
      ntp_keeps_earliest a.order _ _ gave (served n e ok) (later n)
    have wellFormed : given.reading.earliest ≤ given.reading.latest := ntp_well_formed gave
    have := sleeps_past below (ok ▸ slept)
    omega

/-- G9, across any two clocks on one timescale. -/
theorem ntp_consistent {τ : Nat → Nat} {h₁ h₂ : History} {w₁ w₂ : Window} {c₁ c₂ : Call}
    (a₁ : Honest τ h₁ w₁) (a₂ : Honest τ h₂ w₂) (s₁ : (h₁.clock w₁).calls c₁)
    (s₂ : (h₂.clock w₂).calls c₂) (after : c₁.ret ≤ c₂.inv) :
    c₁.reading.earliest ≤ c₂.reading.latest :=
  consistent (honest_calls a₁ s₁).2.1 (ntp_bracketed a₂ s₂) after

/-- G10. -/
theorem ntp_ordered {τ : Nat → Nat} {h₁ h₂ : History} {w₁ w₂ : Window} {c₁ c₂ : Call}
    (a₁ : Honest τ h₁ w₁) (a₂ : Honest τ h₂ w₂) (s₁ : (h₁.clock w₁).calls c₁)
    (s₂ : (h₂.clock w₂).calls c₂) (apart : c₁.reading.latest < c₂.reading.earliest) :
    c₁.inv < c₂.ret :=
  ordered (ntp_bracketed a₁ s₁) (honest_calls a₂ s₂).2.1 apart

/-- G11. -/
theorem ntp_commit_wait {τ : Nat → Nat} {h₁ h₂ : History} {w₁ w₂ : Window} {wt : Guarantees.Wait}
    {c : Call} (a₁ : Honest τ h₁ w₁) (a₂ : Honest τ h₂ w₂) (waited : (h₁.clock w₁).waits wt)
    (served : (h₂.clock w₂).calls c) (after : wt.res ≤ c.inv) : wt.reading.latest < c.reading.latest :=
  commit_wait (ntp_waited a₁ waited) (ntp_bracketed a₂ served) after

/-! ## The hypotheses can be met

Three servers with exact stamps, a round trip that takes no time, and a system
clock and an unslewed clock that keep `unleapt` time. A clock built ten seconds
into a history reads, and with an inserted leap at 100 s it hears of it as it's
built, reads, syncs at 200 s and reads again. -/

namespace Example

def time (i : Nat) : Nat := max 1000000000 (min i 3000000000000000)

def instant (t : Taken.Taken) : Int := t.moment.unslewed

def moment (n : Nat) : Taken.Moment := at' n n 0

def seconds (k : Nat) : Nat := 1000000000 * k

theorem time_seconds {k : Nat} (h : 1 ≤ k ∧ k ≤ 3000000) : time (seconds k) = seconds k := by
  unfold time seconds; omega

/-- A server `d` from the system clock, `k` seconds in. -/
def answer (k : Nat) (d : Int) : Heard Unit :=
  ⟨moment (seconds k), seconds k, ⟨d, 955⟩, ⟨d, 955⟩, none, true⟩

def heard (k : Nat) (d : Int) : List (Heard Unit) := [answer k d, answer k d, answer k d]

def kept (k : Nat) (d : Int) : Taken.Taken := ⟨⟨d, 955⟩, moment (seconds k)⟩

/-- The wire form of a whole second, `k` of them in, less `back`. -/
def stamp (k : Nat) (back : Int) : Int := ((k : Int) - back + 2208988800) * 4294967296

def correct (shift : Int → Int) (k : Nat) (back : Int) (h : 1 ≤ k ∧ k ≤ 3000000)
    (side : back = 0 ∨ back = 1 ∧ 2 ≤ k) (leapt : shift (seconds k) = -back * 1000000000) :
    Correct shift (time (seconds k)) (time (seconds k)) (moment (seconds k)) (moment (seconds k))
      ⟨-back * 1000000000, 955⟩ := by
  have now := time_seconds h
  have wall : (moment (seconds k)).wall = (k : Int) * 1000000000 := by
    simp only [moment, at', seconds]
    omega
  have resolves : Ntp.fromNtp (stamp k back) (k * 1000000000) =
      (k : Int) * 1000000000 - back * 1000000000 := by
    have seconds : stamp k back / 4294967296 = (k : Int) - back + 2208988800 :=
      Int.mul_ediv_cancel _ (by omega)
    have fraction : stamp k back % 4294967296 = 0 := Int.mul_emod_left _ _
    unfold Ntp.fromNtp
    dsimp only
    rw [seconds, fraction]
    omega
  exact
    { x := ⟨k * 1000000000, k * 1000000000 - back * 1000000000,
        k * 1000000000 - back * 1000000000, k * 1000000000⟩
      delay := 0, dispersion := 0, n := 20, r2 := stamp k back, r3 := stamp k back
      t1 := wall.symm
      received := by simp only [u64Max]; omega
      t2 := resolves.symm
      t3 := resolves.symm
      words := by decide
      measures := by
        have o : Ntp.offset ⟨k * 1000000000, k * 1000000000 - back * 1000000000,
            k * 1000000000 - back * 1000000000, k * 1000000000⟩ = -back * 1000000000 := by
          unfold Ntp.offset Ntp.half
          dsimp only
          split <;> omega
        have b : Ntp.bound ⟨k * 1000000000, k * 1000000000 - back * 1000000000,
            k * 1000000000 - back * 1000000000, k * 1000000000⟩
            (Ntp.rootDistance 0 0 + Ntp.precision 20 + 1) = 955 := by
          have d : (Ntp.rootDistance 0 0 : Int) + Ntp.precision 20 + 1 = 955 := by decide
          simp only [Ntp.bound, Ntp.roundTrip, d, Int.sub_self]
          decide
        unfold Ntp.sample
        rw [o, b, ite_eq_left (by simp only [i64Min, i64Max]; omega)]
        rfl
      R2 := seconds k
      R3 := seconds k
      near2 := by
        rw [leapt]
        have : (seconds k : Int) + -back * 1000000000 -
            (k * 1000000000 - back * 1000000000) = 0 := by unfold seconds; omega
        have other : (k : Int) * 1000000000 - back * 1000000000 -
            (seconds k + -back * 1000000000) = 0 := by unfold seconds; omega
        rw [this, other]
        simp only [Int.zero_mul]
        omega
      near3 := by
        rw [leapt]
        have : (seconds k : Int) + -back * 1000000000 -
            (k * 1000000000 - back * 1000000000) = 0 := by unfold seconds; omega
        have other : (k : Int) * 1000000000 - back * 1000000000 -
            (seconds k + -back * 1000000000) = 0 := by unfold seconds; omega
        rw [this, other]
        simp only [Int.zero_mul]
        omega
      order := by rw [now]; unfold seconds; omega
      replied := by rw [now]; exact Int.le_refl _
      aging := by
        have d : drift 0 = 0 := by decide
        simp only [moment, at', Int.sub_self, d]
        rw [now]
        omega
      counted := by
        have day : Leap.day = 86400000000000 := by decide
        dsimp only
        omega
      a6 := ⟨0, 0, time (seconds k), time (seconds k), 0, by omega, by omega,
        by simp [moment, at'], by simp [moment, at'], by simp [moment, at']⟩
      a5 := fun _ => by simp [A5, ρ, moment, at']
      seen := fun _ => .inl rfl }

theorem moment_valid {k : Nat} (h : k ≤ 3000000) : (moment (seconds k)).Valid := by
  simp only [Taken.Moment.Valid, moment, at', seconds, u64Max]
  omega

theorem answers {shift : Int → Int} {k : Nat} {back : Int} {s : Take.Synced}
    (h : 1 ≤ k ∧ k ≤ 3000000) (side : back = 0 ∨ back = 1 ∧ 2 ≤ k)
    (leapt : shift (seconds k) = -back * 1000000000)
    (taken : s.taken = kept k (-back * 1000000000)) :
    Answers shift time (seconds k) (seconds k) s (heard k (-back * 1000000000)) := by
  have small : -1000000000 ≤ -back * 1000000000 ∧ -back * 1000000000 ≤ 0 := by omega
  have each : ∀ x ∈ heard k (-back * 1000000000), x = answer k (-back * 1000000000) := by
    simp [heard]
  have valid : (⟨-back * 1000000000, 955⟩ : Sample.Sample).Valid := by
    simp only [Sample.Sample.Valid, i64Min, i64Max, u64Max]; omega
  have unaged : Aged.aged ⟨-back * 1000000000, 955⟩ (moment (seconds k)) (moment (seconds k)) =
      some ⟨-back * 1000000000, 955⟩ := by
    have w : widening (moment (seconds k)) (moment (seconds k)) = some 0 := by
      simp [widening, Taken.Moment.suspendedBefore, moment, at', slewedElapsed, slack, excused,
        Taken.step, maxStep, u64Max]
      decide
    have e : Taken.elapsed (moment (seconds k)) (moment (seconds k)) = 0 := by
      simp [Taken.elapsed]
    have d : drift 0 = 0 := by decide
    have o : clampI64 (-back * 1000000000) = -back * 1000000000 := by
      simp only [clampI64, i64Min, i64Max]; omega
    simp only [Aged.aged, Aged.agedBy, w, e, d, Option.map_some, Int.sub_self, Int.add_zero,
      Int.sub_zero, o]
    rfl
  refine
    { aged := fun x hx => ?_, valid := fun x hx => ?_, stamped := ?_, later := fun x hx => ?_
      instants := fun x hx => ?_, enough := by simp [heard, minAnswers]
      majority := by simp [heard, answer], correct := fun x hx _ => ?_, voted := ?_, fits := ?_ }
  · rw [each x hx, taken]; exact unaged
  · rw [each x hx]; exact ⟨valid, valid, moment_valid h.2⟩
  · rw [taken]; exact moment_valid h.2
  · rw [each x hx, taken]; exact Int.le_refl _
  · rw [each x hx]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · rw [each x hx, taken]; exact ⟨correct shift k back h side leapt⟩
  · have m : (heard k (-back * 1000000000)).map Heard.marked =
        [((⟨-back * 1000000000, 955⟩, none), true), ((⟨-back * 1000000000, 955⟩, none), true),
          ((⟨-back * 1000000000, 955⟩, none), true)] := rfl
    have e : s.taken.sample = ⟨-back * 1000000000, 955⟩ := by rw [taken]; rfl
    rw [m, e]
    have sides : back = 0 ∨ back = 1 := by omega
    rcases sides with rfl | rfl
    · exact ⟨id, [⟨-955, false⟩, ⟨-955, false⟩, ⟨-955, false⟩, ⟨955, true⟩, ⟨955, true⟩,
        ⟨955, true⟩], ⟨⟨0, 955⟩, [true, true, true], []⟩, by simp [Edge.Le], by decide, rfl, rfl⟩
    · exact ⟨id, [⟨-1000000955, false⟩, ⟨-1000000955, false⟩, ⟨-1000000955, false⟩,
        ⟨-999999045, true⟩, ⟨-999999045, true⟩, ⟨-999999045, true⟩],
        ⟨⟨-1000000000, 955⟩, [true, true, true], []⟩, by simp [Edge.Le], by decide, rfl, rfl⟩
  · rw [time_seconds h, taken]
    simp only [kept, moment, at', seconds, i64Min, i64Max]
    omega

/-- Reading a window of such samples rests on nothing false. -/
theorem assumed {w : Window} {p : Nat}
    (samples : ∀ t ∈ w.samples, ∃ n : Nat, t.moment = moment n ∧ 1000000000 ≤ n ∧ n ≤ p)
    (bound : p ≤ 3000000000000000) (low : 1000000000 ≤ p) :
    Assumed time 1 instant instant w (moment p) p := by
  have tp : time p = p := by unfold time; omega
  refine ⟨by simp only [Taken.Moment.Valid, moment, at', u64Max]; omega, 0, 1, by omega,
    fun a ha b hb => ?_, fun t ht => ?_⟩
  · obtain ⟨n, hn, _⟩ := samples a ha
    obtain ⟨n', hn', _⟩ := samples b hb
    simp only [deviation, instant, hn, hn', moment, at']
    omega
  · obtain ⟨n, hn, lo, hi⟩ := samples t ht
    have e : Taken.elapsed t.moment (moment p) = (p : Int) - n := by
      simp only [Taken.elapsed, hn, moment, at']; omega
    have base := (of_within w.samples).2.2
    have same : ∀ x : Int, 0 ≤ x → A5 x x := fun x hx => by simp only [A5, ρ]; omega
    refine ⟨{ a6 := ⟨p - n, 0, instant t, time p, 0, ?_, by omega, ?_, ?_, ?_⟩
              seen := fun _ => .inl rfl
              counted := fun _ => ?_
              nanos := ?_
              valid := ?_ }⟩
    · simp only [instant, hn, moment, at', tp]; omega
    · simp [instant, hn, moment, at']
    · simp [moment, at', tp]
    · simp only [instant, hn, moment, at', tp]; omega
    · rw [e]
      have m0 : 0 ≤ min ((p : Int) - n) w.drift.baseline := by
        unfold Window.drift; omega
      refine ⟨min ((p : Int) - n) w.drift.baseline,
        (p : Int) - n - min ((p : Int) - n) w.drift.baseline, by dsimp only; omega, same _ m0,
        same _ (by omega), ?_⟩
      unfold Wander floorPpb
      omega
    · simp only [instant, hn, moment, at']; omega
    · rw [hn]
      simp only [Taken.Moment.Valid, moment, at', u64Max]
      omega

def build (announced : Option Across.Second) : Take.Synced :=
  ⟨kept 2678310 0, seconds 2678309 - 955, seconds 2678310 + 955, announced⟩

def smooth : History := ⟨seconds 2678310, seconds 2678310, build none, [.read (moment (seconds 2678311)) (seconds 2678311)]⟩

def first : Window := ⟨[], kept 2678310 0, ⟨none, none⟩⟩

theorem steady_time : Guarantees.Steady time := fun a b h => by unfold time; omega

theorem first_samples {l : Leaps} (p : Nat) (h : seconds 2678310 ≤ p) :
    ∀ t ∈ (⟨[], kept 2678310 0, l⟩ : Window).samples,
      ∃ n : Nat, t.moment = moment n ∧ 1000000000 ≤ n ∧ n ≤ p := by
  intro t ht
  simp only [Window.samples, window, List.nil_append, List.mem_singleton] at ht
  subst ht
  exact ⟨seconds 2678310, rfl, by decide, h⟩

/-- A clock with no leap that meets every hypothesis, and reads. -/
theorem smooth_is_honest :
    Honest time smooth first ∧ ∃ c, (smooth.clock first).calls c := by
  have ran : Ran time 1 instant instant smooth first := by
    refine ⟨rfl, ⟨?_, ?_⟩, ?_, trivial⟩
    · simp [smooth, History.all, Event.Before, Event.first, seconds]
    · simp [smooth, History.all, Event.Sane]
    · exact assumed (first_samples _ (by decide)) (by decide) (by decide)
  refine ⟨.smooth (by decide) steady_time (fun i => by unfold time u64Max; omega) ran ?_, ?_⟩
  · intro e he
    simp only [smooth, History.all, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · have a := answers (shift := fun _ => 0) (k := 2678310) (back := 0) (s := build none) (by decide)
        (.inl rfl) rfl rfl
      exact ⟨⟨Unit, _, a⟩, by simp [build, kept, instant, moment, at', time, seconds],
        by simp [Held, build, kept, instant, moment, at', seconds]⟩
    · trivial
  · cases hr : first.read (moment (seconds 2678311)) with
    | none => exact absurd hr (by decide)
    | some r =>
      have served : (Floor.hold Floor.start r).2 = .ok r := by
        have : Floor.peek Floor.start r = .ok r := by
          unfold Floor.peek Floor.start
          simp
        simp [Floor.hold, this]
      refine ⟨⟨seconds 2678311, seconds 2678311, r⟩, 0, r, seconds 2678311, ?_, Nat.le_refl _, Nat.le_refl _,
        served⟩
      simp [smooth, raws, hr]

def jump : Jump := ⟨false, seconds 2678400⟩

def inserted : Across.Second := ⟨seconds 2678400, .inserted⟩

def cleared' : Take.Synced :=
  ⟨kept 2678500 (-1000000000), seconds 2678498 - 955, seconds 2678499 + 955, none⟩

def leaping : History :=
  ⟨seconds 2678310, seconds 2678310, build (some inserted),
    [.read (moment (seconds 2678311)) (seconds 2678311), .sync (seconds 2678500) (seconds 2678500) cleared',
      .read (moment (seconds 2678501)) (seconds 2678501)]⟩

def pending : Window := ⟨[], kept 2678310 0, ⟨some inserted, none⟩⟩

theorem first_of {k : Nat} {back : Int} {s : Take.Synced}
    (h : 1 ≤ k ∧ k ≤ 3000000) (taken : s.taken = kept k (-back * 1000000000)) :
    First time (seconds k) (seconds k) s.taken.moment (heard k (-back * 1000000000)) 0 := by
  have now := time_seconds h
  have e : s.taken.moment = moment (seconds k) := by rw [taken]; rfl
  unfold First
  rw [e, now]
  let still : A6 (moment (seconds k)) (moment (seconds k)) (seconds k) (seconds k) :=
    { counted := 0, pause := 0, read₀ := seconds k, read₁ := seconds k, stepped := 0
      split := by omega, paused := by omega, near₀ := by simp [moment, at']
      near₁ := by simp [moment, at'], system := by simp [moment, at'] }
  exact ⟨answer k (-back * 1000000000), by simp [heard], rfl, by simp [heard],
    by simp [answer, moment, at'], still, fun _ => by simp [still, A5, ρ, answer, moment, at'], fun _ => .inl rfl⟩

theorem leap_sync {k : Nat} {back : Int} {s : Take.Synced} (h : 1 ≤ k ∧ k ≤ 3000000)
    (side : back = 0 ∨ back = 1 ∧ 2 ≤ k) (leapt : jump.shift (seconds k) = -back * 1000000000)
    (taken : s.taken = kept k (-back * 1000000000))
    (begun : s.begun = seconds k - 1000000000 * back.toNat - 955 - 1000000000)
    (ended : s.ended = seconds k - 1000000000 * back.toNat + 955)
    (told : ∀ c, s.announced = some c →
      c.monthEnd = monthEndOf s.begun ∧ c.monthEnd ≤ s.begun + Leap.day) :
    Sync jump time 1 instant instant (seconds k) (seconds k) s := by
  have a := answers (shift := jump.shift) h side leapt taken
  have ends : earliestOf ⟨-back * 1000000000, 955⟩ (moment (seconds k)) =
        seconds k - 1000000000 * back.toNat - 955 ∧
      latestOf ⟨-back * 1000000000, 955⟩ (moment (seconds k)) =
        seconds k - 1000000000 * back.toNat + 955 := by
    have low : 1000000000 ≤ seconds k := by unfold seconds; omega
    have high : seconds k ≤ 3000000000000000 := by unfold seconds; omega
    have two : back = 1 → 2000000000 ≤ seconds k := by unfold seconds; omega
    simp only [earliestOf, latestOf, middleOf, moment, at', u64Max]
    generalize seconds k = N at *
    rcases side with rfl | ⟨rfl, _⟩
    · simp only [Int.neg_zero, Int.zero_mul, Int.add_zero, Int.toNat_zero, Nat.mul_zero,
        Nat.sub_zero]
      omega
    · have := two rfl
      simp only [show (1 : Int).toNat = 1 from rfl, Nat.mul_one]
      omega
  have now := time_seconds h
  have phys : instant s.taken = time (seconds k) := by
    rw [taken, now]
    simp [instant, kept, moment, at']
  have same : widest (heard k (-back * 1000000000)) s.taken.moment = 0 := by
    have e : s.taken.moment = moment (seconds k) := by rw [taken]; rfl
    have w : widening (moment (seconds k)) (moment (seconds k)) = some 0 := by
      simp [widening, Taken.Moment.suspendedBefore, moment, at', slewedElapsed, slack, excused,
        Taken.step, maxStep, u64Max]
      decide
    simp [widest, heard, answer, e, w]
  have none : unseen (heard k (-back * 1000000000)) s.taken.moment 0 = 0 := by
    have d : drift 0 = 0 := by decide
    simp [unseen, same, d]
  refine
    { announced := told
      answers := ⟨Unit, _, List.replicate 3 (seconds k - 1000000000 * back.toNat - 955, true),
        List.replicate 3 (seconds k - 1000000000 * back.toNat + 955, true), 0, a,
        List.pairwise_replicate.mpr (.inr (Nat.le_refl _)),
        List.pairwise_replicate.mpr (.inr (Nat.le_refl _)), ?_, ?_, ?_, ?_, first_of h taken, ?_⟩
      phys := phys
      before := fun early => ?_
      after := fun late => ?_ }
  · simp only [heard, answer, List.map_cons, List.map_nil, ends.1]
    exact .refl _
  · simp only [heard, answer, List.map_cons, List.map_nil, taken, kept, ends.2]
    exact .refl _
  · rw [begun, none]; simp [List.replicate, spannedBegun, Across.median, second_eq]
  · rw [ended]; simp [List.replicate, Across.median]
  · rw [none, Nat.add_zero]; omega
  · have zero : back = 0 := by
      rcases side with h0 | ⟨one, _⟩
      · exact h0
      · have : jump.shift (seconds k) = 0 := by
          unfold Jump.shift
          rw [now] at early
          exact ite_eq_left (by omega)
        omega
    subst zero
    simp [Held, taken, kept, instant, moment, at', seconds]
  · have one : back = 1 := by
      rcases side with zero | ⟨h1, _⟩
      · subst zero
        have : jump.shift (seconds k) = jump.step := by
          unfold Jump.shift
          rw [now] at late
          exact ite_eq_right (by omega)
        rw [this] at leapt
        simp [jump, Jump.step] at leapt
      · exact h1
    subst one
    simp [Held, taken, kept, instant, moment, at', seconds, jump, Jump.step]

/-- A clock across an inserted leap that meets every hypothesis: the sync past
the leap restarts its window. -/
theorem leaping_is_honest : Honest (jump.actual time) leaping pending := by
  have world : World jump time 1 :=
    ⟨steady_time, fun i => by unfold time u64Max; omega, by decide, ⟨⟨0, by decide⟩, by decide⟩,
      by decide⟩
  have restarted : (take pending cleared').1 = ⟨[], kept 2678500 (-1000000000), ⟨none, some (seconds 2678400)⟩⟩ := by
    rfl
  have ran : Ran time 1 instant instant leaping pending := by
    refine ⟨rfl, ⟨?_, ?_⟩, ?_⟩
    · simp [leaping, History.all, Event.Before, Event.first, seconds]
    · simp [leaping, History.all, Event.Sane]
    · refine ⟨assumed (first_samples _ (by decide)) (by decide) (by decide),
        assumed (first_samples _ (by decide)) (by decide) (by decide), ?_, trivial⟩
      show Assumed time 1 instant instant (take pending cleared').1 (moment (seconds 2678501))
        (seconds 2678501)
      rw [restarted]
      refine assumed (fun t ht => ?_) (by decide) (by decide)
      simp only [Window.samples, window, List.nil_append, List.mem_singleton] at ht
      subst ht
      exact ⟨seconds 2678500, rfl, by decide, by decide⟩
  refine .leap jump world ran (fun e he => ?_) (.atBuild ⟨inserted, rfl, rfl, .inr rfl⟩)
  simp only [leaping, History.all, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · refine leap_sync (k := 2678310) (back := 0) (by decide) (.inl rfl) (by decide) rfl rfl rfl
      fun c hc => ?_
    cases hc
    decide
  · trivial
  · exact leap_sync (k := 2678500) (back := 1) (by decide) (.inr ⟨rfl, by decide⟩) (by decide) rfl
      (by decide) (by decide) (fun c hc => by cases hc)
  · trivial

/-- The clock with no leap announced, read only before the inserted one. -/
theorem unheard_is_honest :
    Honest (jump.actual time) smooth first ∧ ∃ c, (smooth.clock first).calls c := by
  have world : World jump time 1 :=
    ⟨steady_time, fun i => by unfold time u64Max; omega, by decide, ⟨⟨0, by decide⟩, by decide⟩,
      by decide⟩
  have ran : Ran time 1 instant instant smooth first := by
    refine ⟨rfl, ⟨?_, ?_⟩, ?_, trivial⟩
    · simp [smooth, History.all, Event.Before, Event.first, seconds]
    · simp [smooth, History.all, Event.Sane]
    · exact assumed (first_samples _ (by decide)) (by decide) (by decide)
  refine ⟨.leap jump world ran (fun e he => ?_) (.never ?_), smooth_is_honest.2⟩
  · simp only [smooth, History.all, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact leap_sync (k := 2678310) (back := 0) (by decide) (.inl rfl) (by decide) rfl rfl rfl
        (fun c hc => by cases hc)
    · trivial
  · have read : (raws first smooth.events).all
        (fun x => decide (time x.2 < jump.at ∧ x.1.latest < jump.monthEnd - Leap.second)) =
        true := by decide
    exact fun x hx => of_decide_eq_true (List.all_eq_true.mp read x hx)

/-- The clock of `smooth` was primed by three answers that agree, and reads. -/
theorem smooth_is_primed :
    Primed (α := Unit) id (List.replicate 3 (some (⟨0, 955⟩, none)))
        [⟨-955, false⟩, ⟨-955, false⟩, ⟨-955, false⟩, ⟨955, true⟩, ⟨955, true⟩, ⟨955, true⟩]
        smooth first ∧ ∃ c, (smooth.clock first).calls c := by
  refine ⟨⟨by rfl, rfl, fun a ha => ?_, ?_, ?_, ?_⟩, smooth_is_honest.2⟩
  · simp only [List.replicate, List.filterMap_cons, id_eq, List.filterMap_nil, List.mem_cons,
      List.not_mem_nil, or_false, or_self] at ha
    subst ha
    unfold Sample.Sample.Valid
    decide
  · simp [Edge.Le]
  · decide
  · exact ⟨by simp [smooth, History.all, Event.Before, Event.first, seconds],
      by simp [smooth, History.all, Event.Sane]⟩

/- It reads before the leap and after it. -/
example : (raws pending leaping.events).length = 2 := by decide

/-! ### A wait that sleeps

The clock of `smooth` read twice, three seconds apart: each theorem above on a
history has its hypotheses met together here, waits included, and `σ` is the
three seconds. -/

def p₁ : Nat := seconds 2678311

def p₂ : Nat := seconds 2678314

def waiting : History :=
  ⟨seconds 2678310, seconds 2678310, build none, [.read (moment p₁) p₁, .read (moment p₂) p₂]⟩

def stamped : Span := ⟨2678310999498794, 2678311000501206⟩

def later : Span := ⟨2678313997998041, 2678314002001959⟩

def call₁ : Call := ⟨p₁, p₁, stamped⟩

def call₂ : Call := ⟨p₂, p₂, later⟩

def waited : Guarantees.Wait := ⟨stamped, p₂, call₂⟩

/-- A first pass that reads `stamped` at `p₁`, then every pass `e` at `q`. -/
def passes (e : Span) (q : Nat) (n : Nat) : Polled Unit :=
  if n = 0 then ⟨p₁, p₁, .ok stamped⟩ else ⟨q, q, .ok e⟩

theorem waiting_is_honest : Honest time waiting first := by
  have ran : Ran time 1 instant instant waiting first := by
    refine ⟨rfl, ⟨?_, ?_⟩, ?_⟩
    · simp [waiting, History.all, Event.Before, Event.first, p₁, p₂, seconds]
    · simp [waiting, History.all, Event.Sane]
    · exact ⟨assumed (first_samples _ (by decide)) (by decide) (by decide),
        assumed (first_samples _ (by decide)) (by decide) (by decide), trivial⟩
  refine .smooth (by decide) steady_time (fun i => by unfold time u64Max; omega) ran ?_
  intro e he
  simp only [waiting, History.all, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · have a := answers (shift := fun _ => 0) (k := 2678310) (back := 0) (s := build none) (by decide)
      (.inl rfl) rfl rfl
    exact ⟨⟨Unit, _, a⟩, by simp [build, kept, instant, moment, at', time, seconds],
      by simp [Held, build, kept, instant, moment, at', seconds]⟩
  · trivial
  · trivial

theorem waiting_serves : (waiting.clock first).calls call₁ ∧ (waiting.clock first).calls call₂ :=
  ⟨⟨0, stamped, p₁, by decide, Nat.le_refl _, Nat.le_refl _, by decide⟩,
    ⟨1, later, p₂, by decide, Nat.le_refl _, Nat.le_refl _, by decide⟩⟩

theorem waiting_waits : (waiting.clock first).waits waited := by
  refine ⟨p₁, [passes later p₂ 0, passes later p₂ 1], fun c hc => ?_, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · refine ⟨Nat.le_refl _, Nat.le_refl _, by decide, fun r h => ?_⟩
    cases h
    exact waiting_serves.1
  · refine ⟨by decide, Nat.le_refl _, Nat.le_refl _, fun r h => ?_⟩
    cases h
    exact waiting_serves.2

theorem waiting_is_primed :
    Primed (α := Unit) id (List.replicate 3 (some (⟨0, 955⟩, none)))
        [⟨-955, false⟩, ⟨-955, false⟩, ⟨-955, false⟩, ⟨955, true⟩, ⟨955, true⟩, ⟨955, true⟩]
        waiting first := by
  refine ⟨by rfl, rfl, fun a ha => ?_, smooth_is_primed.1.sorted, smooth_is_primed.1.perm, ?_⟩
  · exact smooth_is_primed.1.valid a ha
  · exact ⟨by simp [waiting, History.all, Event.Before, Event.first, p₁, p₂, seconds],
      by simp [waiting, History.all, Event.Sane]⟩

/-- `ntp_wait_progress` on a wait that sleeps once, then finds `latest` passed. -/
theorem waiting_progress :
    sleeps (F := Unit) stamped (passes later p₂ 0).result = some 1002413 ∧
    ∃ n, wait stamped ((List.range (n + 1)).map (passes later p₂)) = some (passes later p₂ n) ∧
      (n = 0 ∨ ∃ m e, n = m + 1 ∧ (passes later p₂ m).result = .ok e ∧
        e.earliest ≤ stamped.latest ∧
        time (passes later p₂ n).ret ≤
          stamped.latest + (e.latest - e.earliest) + 1 + seconds 3) := by
  refine ⟨by decide, ntp_wait_progress (given := call₁) waiting_is_honest waiting_serves.1
    (by decide) (fun n e h => ?_) (fun n => ?_) (fun n ns h _ => ?_) ⟨1, by decide⟩⟩
  · cases n <;> cases h
    · exact waiting_serves.1
    · exact waiting_serves.2
  · cases n
    · exact Nat.le_refl _
    · show p₁ ≤ p₂
      decide
  · cases n with
    | zero =>
      have t₁ : time p₁ = p₁ := time_seconds (by decide)
      have t₂ : time p₂ = p₂ := time_seconds (by decide)
      have apart : p₂ = p₁ + seconds 3 := by decide
      show time p₂ ≤ time p₁ + ns + seconds 3
      omega
    | succ n =>
      have done : sleeps (F := Unit) call₁.reading (.ok later) = none := by decide
      exact absurd (done.symm.trans h) (by simp)

example : WellFormed call₁ := ntp_well_formed waiting_serves.1
example : call₁.reading.Capped := ntp_capped waiting_serves.1
example := ntp_synced_before_reading waiting_is_primed waiting_serves.1
example := ntp_synced_before_wait waiting_is_primed waiting_waits
example : Bracketed time call₁ := ntp_bracketed waiting_is_honest waiting_serves.1
example : PassedFrom time 0 call₁.ret :=
  ntp_passed waiting_is_honest waiting_serves.1 (by decide)
example : ∀ t, t ≤ call₁.inv → time t < stamped.latest + 1 :=
  ntp_not_yet waiting_is_honest waiting_serves.1 (Nat.lt_succ_self _)
example : PassedFrom time stamped.latest waited.res := ntp_waited waiting_is_honest waiting_waits
example : KeepsEarliest (waiting.clock first) := ntp_keeps_earliest waiting_is_primed.order
example : stamped.latest < call₂.reading.earliest :=
  ntp_passed_stays_passed waiting_is_primed.order waiting_waits waiting_serves.2 (Nat.le_refl _)
example : call₁.reading.earliest ≤ call₂.reading.latest :=
  ntp_consistent waiting_is_honest waiting_is_honest waiting_serves.1 waiting_serves.2 (by decide)
example : call₁.inv < call₂.ret :=
  ntp_ordered waiting_is_honest waiting_is_honest waiting_serves.1 waiting_serves.2 (by decide)
example : stamped.latest < call₂.reading.latest :=
  ntp_commit_wait waiting_is_honest waiting_is_honest waiting_waits waiting_serves.2 (Nat.le_refl _)

/-! ### Across the leap

The same wait on `leaping`: it sleeps on a reading from before the inserted
second and finds `latest` passed on one from after it. `σ` is loose, 190 s, as
the history reads nothing between. -/

def p₃ : Nat := seconds 2678501

def after : Span := ⟨2678499999498794, 2678500000501206⟩

theorem leaping_serves :
    (leaping.clock pending).calls call₁ ∧ (leaping.clock pending).calls ⟨p₃, p₃, after⟩ :=
  ⟨⟨0, stamped, p₁, by decide, Nat.le_refl _, Nat.le_refl _, by decide⟩,
    ⟨1, after, p₃, by decide, Nat.le_refl _, Nat.le_refl _, by decide⟩⟩

theorem leaping_waits : (leaping.clock pending).waits ⟨stamped, p₃, ⟨p₃, p₃, after⟩⟩ := by
  refine ⟨p₁, [passes after p₃ 0, passes after p₃ 1], fun c hc => ?_, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · refine ⟨Nat.le_refl _, Nat.le_refl _, by decide, fun r h => ?_⟩
    cases h
    exact leaping_serves.1
  · refine ⟨by decide, Nat.le_refl _, Nat.le_refl _, fun r h => ?_⟩
    cases h
    exact leaping_serves.2

theorem leaping_progress :
    sleeps (F := Unit) stamped (passes after p₃ 0).result = some 1002413 ∧
    ∃ n, wait stamped ((List.range (n + 1)).map (passes after p₃)) = some (passes after p₃ n) ∧
      (n = 0 ∨ ∃ m e, n = m + 1 ∧ (passes after p₃ m).result = .ok e ∧
        e.earliest ≤ stamped.latest ∧
        jump.actual time (passes after p₃ n).ret ≤
          stamped.latest + (e.latest - e.earliest) + 1 + seconds 190) := by
  refine ⟨by decide, ntp_wait_progress (given := call₁) leaping_is_honest leaping_serves.1
    (by decide) (fun n e h => ?_) (fun n => ?_) (fun n ns h _ => ?_) ⟨1, by decide⟩⟩
  · cases n <;> cases h
    · exact leaping_serves.1
    · exact leaping_serves.2
  · cases n
    · exact Nat.le_refl _
    · show p₁ ≤ p₃
      decide
  · cases n with
    | zero =>
      have apart : jump.actual time p₃ ≤ jump.actual time p₁ + seconds 190 := by decide
      show jump.actual time p₃ ≤ jump.actual time p₁ + ns + seconds 190
      omega
    | succ n =>
      have done : sleeps (F := Unit) call₁.reading (.ok after) = none := by decide
      exact absurd (done.symm.trans h) (by simp)

example : PassedFrom (jump.actual time) stamped.latest p₃ :=
  ntp_waited leaping_is_honest leaping_waits
example : stamped.latest < after.latest :=
  ntp_commit_wait leaping_is_honest leaping_is_honest leaping_waits leaping_serves.2 (Nat.le_refl _)

end Example

end BoundedClock.History
