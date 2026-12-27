import BoundedClock.History

/-!
# Fault on detection

G13 for an `NtpClock`: at a moment where the clock's state shows a violation
it can't absorb, `now` faults, and a wait that reads it resolves with that
fault. Nothing here assumes anything of the servers or of time.

`read` is `Now.reading` of a window, the model the other guarantees read
through, and `now` is `Sampled::now` over it with the floor's fault;
`calls_iff` ties it to the clock they're about. `Detected` is said of the
window, the floor and the moment, from each sample's ends, not of what `read`
returns.
-/

namespace BoundedClock.Fault

open Leap Across Sample Drift Taken Measured Meet Now Select Vote Take Guarantees History

/-! ## The model, with faults -/

/-- `Window::read`. -/
def read (w : Window) (m : Moment) : Except ClockFault Span :=
  reading w.older w.newest m fun latest => decide (w.leaps.mayBePast latest)

/-- `read` over the window's samples and drift. -/
theorem read_eq (w : Window) (m : Moment) : read w m =
    match Taken.range w.newest m w.drift with
    | none => .error (rangeFault w.newest m)
    | some _ =>
      if breaksLimit w.samples then .error .drifted
      else match meet (w.samples.filterMap (Taken.range · m w.drift)) with
        | none => .error .drifted
        | some p =>
          match spanning p.1 p.2 with
          | none => .error .unsynchronized
          | some r =>
            if w.leaps.mayBePast r.latest then .error .unsynchronized else .ok r := by
  unfold read reading
  simp only [decide_eq_true_eq]
  rfl

/-- `Floor::hold`'s result. -/
def serve (f : Floor.Floor) (raw : Span) : Except ClockFault Span :=
  match (Floor.hold f raw).2 with
  | .ok r => .ok r
  | .regressed short => .error (.regressed short)

/-- `Sampled::now`. -/
def now (w : Window) (f : Floor.Floor) (m : Moment) : Except ClockFault Span :=
  match read w m with
  | .error e => .error e
  | .ok raw => serve f raw

/-! ## What the clock can detect -/

/-- The step is past `MAX_STEP`, both uncertainties and the excused slew. -/
def PastLimit (a m : Moment) : Prop :=
  maxStep + slack a m + excused (slewedElapsed a m) < max (jump a m) (-jump a m)

/-- The sample can be read at `m`: no suspend since it, and no jump. -/
def Readable (t : Taken.Taken) (m : Moment) : Prop :=
  ¬t.moment.suspendedBefore m ∧ ¬PastLimit t.moment m

instance (a m : Moment) : Decidable (PastLimit a m) := by unfold PastLimit; infer_instance
instance (t : Taken.Taken) (m : Moment) : Decidable (Readable t m) := by
  unfold Readable; infer_instance

/-- Half the width of a sample's range at `m`: its bound, the drift allowance
and the widening. -/
def reach (g : Drifting) (t : Taken.Taken) (m : Moment) : Int :=
  t.sample.bound + grown g (elapsed t.moment m) +
    min u64Max (min u64Max (max (jump t.moment m) (-jump t.moment m)) + slack t.moment m)

def middle (t : Taken.Taken) (m : Moment) : Int :=
  t.moment.wall + t.sample.offset + elapsed t.moment m

def low (g : Drifting) (t : Taken.Taken) (m : Moment) : Int := middle t m - reach g t m

def high (g : Drifting) (t : Taken.Taken) (m : Moment) : Int := middle t m + reach g t m

/-- A5, or a sample's bound, is broken: the measured range is wholly past the
drift limit. -/
def PastDrift (w : Window) : Prop :=
  ∃ p, measure w.samples = some p ∧ (fastestPpb < p.1 ∨ p.2 < slowestPpb)

/-- Two samples that can be read don't meet. -/
def Apart (w : Window) (m : Moment) : Prop :=
  ∃ a ∈ w.samples, Readable a m ∧ ∃ b ∈ w.samples, Readable b m ∧
    high w.drift a m < low w.drift b m

/-- Where the samples that can be read meet is wider than twice `MAX_BOUND`. -/
def Wide (w : Window) (m : Moment) : Prop :=
  ∀ a ∈ w.samples, Readable a m → ∀ b ∈ w.samples, Readable b m →
    2 * (maxBound : Int) + 1 < high w.drift b m - low w.drift a m

/-- A pending leap may lie within the reading. -/
def LeapPast (w : Window) (m : Moment) : Prop :=
  ∃ c, w.leaps.pending = some c ∧
    ∀ b ∈ w.samples, Readable b m → c.lastSecond ≤ clamp (high w.drift b m)

/-- The reading ends before the floor, or, once it has, hasn't yet begun at
it. -/
def Short (w : Window) (f : Floor.Floor) (m : Moment) : Prop :=
  if f.regressed then
    ∀ a ∈ w.samples, Readable a m → clamp (low w.drift a m) < f.earliest
  else ∃ b ∈ w.samples, Readable b m ∧ clamp (high w.drift b m) < f.earliest

/-- What G13 calls a detected violation the clock can't absorb. -/
def Detected (w : Window) (f : Floor.Floor) (m : Moment) : Prop :=
  ¬Readable w.newest m ∨ PastDrift w ∨ Apart w m ∨ Wide w m ∨ LeapPast w m ∨ Short w f m

instance (w : Window) (m : Moment) : Decidable (Apart w m) := by unfold Apart; infer_instance
instance (w : Window) (m : Moment) : Decidable (Wide w m) := by unfold Wide; infer_instance
instance (w : Window) (f : Floor.Floor) (m : Moment) : Decidable (Short w f m) := by
  unfold Short; infer_instance

instance (w : Window) (m : Moment) : Decidable (LeapPast w m) :=
  match h : w.leaps.pending with
  | none => isFalse fun ⟨_, hc, _⟩ => by simp [h] at hc
  | some c =>
    if all : ∀ b ∈ w.samples, Readable b m → c.lastSecond ≤ clamp (high w.drift b m) then
      isTrue ⟨c, h, all⟩
    else isFalse fun ⟨d, hd, past⟩ => all (by rw [h] at hd; cases hd; exact past)

theorem taken_range (g : Drifting) (t : Taken.Taken) (m : Moment) :
    Taken.range t m g = if Readable t m then some (low g t m, high g t m) else none := by
  unfold Taken.range widening Readable PastLimit
  by_cases s : t.moment.suspendedBefore m
  · simp [s]
  simp only [s, ↓reduceIte, not_false_eq_true, true_and, Taken.step]
  unfold jump
  split <;> rfl

theorem pastDrift_iff (w : Window) : PastDrift w ↔ breaksLimit w.samples = true := by
  unfold PastDrift breaksLimit
  cases measure w.samples <;> simp

instance (w : Window) : Decidable (PastDrift w) := decidable_of_iff _ (pastDrift_iff w).symm

instance (w : Window) (f : Floor.Floor) (m : Moment) : Decidable (Detected w f m) := by
  unfold Detected; infer_instance

theorem newest_mem (w : Window) : w.newest ∈ w.samples := by
  simp [Window.samples, Now.window]

theorem mem_ranges {w : Window} {m : Moment} {p : Int × Int} :
    p ∈ w.samples.filterMap (Taken.range · m w.drift) ↔
      ∃ t ∈ w.samples, Readable t m ∧ p = (low w.drift t m, high w.drift t m) := by
  simp only [List.mem_filterMap, taken_range]
  constructor
  · rintro ⟨t, ht, h⟩
    split at h <;> cases h
    exact ⟨t, ht, ‹_›, rfl⟩
  · rintro ⟨t, ht, r, rfl⟩
    exact ⟨t, ht, ite_eq_left r⟩

theorem ranges_nonempty {w : Window} {m : Moment} (newest : Readable w.newest m) :
    w.samples.filterMap (Taken.range · m w.drift) ≠ [] := by
  intro h
  have : (low w.drift w.newest m, high w.drift w.newest m) ∈
      w.samples.filterMap (Taken.range · m w.drift) :=
    mem_ranges.mpr ⟨_, newest_mem w, newest, rfl⟩
  rw [h] at this
  cases this

theorem apart_iff {w : Window} {m : Moment} (newest : Readable w.newest m) :
    meet (w.samples.filterMap (Taken.range · m w.drift)) = none ↔ Apart w m := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro together
    have overlap : ∀ x ∈ w.samples.filterMap (Taken.range · m w.drift),
        ∀ y ∈ w.samples.filterMap (Taken.range · m w.drift), x.1 ≤ y.2 := by
      intro x hx y hy
      obtain ⟨a, ha, ra, rfl⟩ := mem_ranges.mp hx
      obtain ⟨b, hb, rb, rfl⟩ := mem_ranges.mp hy
      exact Int.not_lt.mp fun short => together ⟨b, hb, rb, a, ha, ra, short⟩
    cases hr : w.samples.filterMap (Taken.range · m w.drift) with
    | nil => exact ranges_nonempty newest hr
    | cons x xs =>
      rw [hr] at h overlap
      obtain ⟨⟨a, ha, ea⟩, ⟨b, hb, eb⟩⟩ := fold_attained x xs
      have := overlap a ha b hb
      simp only [meet] at h
      split at h
      · cases h
      · omega
  · rintro ⟨a, ha, ra, b, hb, rb, short⟩
    cases h : meet (w.samples.filterMap (Taken.range · m w.drift)) with
    | none => rfl
    | some p =>
      obtain ⟨_, _, within, le⟩ := meet_some h
      have x := within _ (mem_ranges.mpr ⟨a, ha, ra, rfl⟩)
      have y := within _ (mem_ranges.mpr ⟨b, hb, rb, rfl⟩)
      dsimp only at x y
      omega

theorem half_past {d : Int} (h : 0 ≤ d) :
    (maxBound : Int) < Ntp.half d ↔ 2 * (maxBound : Int) + 1 < d := by
  unfold Ntp.half maxBound
  split <;> omega

theorem wide_iff {w : Window} {m : Moment} {p : Int × Int}
    (h : meet (w.samples.filterMap (Taken.range · m w.drift)) = some p) :
    spanning p.1 p.2 = none ↔ Wide w m := by
  obtain ⟨⟨a, ha, ea⟩, ⟨b, hb, eb⟩, within, le⟩ := meet_some h
  rw [spanning_none_iff, half_past (by omega)]
  constructor
  · intro wide x hx rx y hy ry
    have u := within _ (mem_ranges.mpr ⟨x, hx, rx, rfl⟩)
    have v := within _ (mem_ranges.mpr ⟨y, hy, ry, rfl⟩)
    dsimp only at u v
    omega
  · intro wide
    obtain ⟨x, hx, rx, rfl⟩ := mem_ranges.mp ha
    obtain ⟨y, hy, ry, rfl⟩ := mem_ranges.mp hb
    have := wide x hx rx y hy ry
    dsimp only at ea eb
    omega

/-- `spanning`'s ends are the highest low and the lowest high, clamped. -/
theorem ends_of {w : Window} {m : Moment} {p : Int × Int} {r : Span}
    (h : meet (w.samples.filterMap (Taken.range · m w.drift)) = some p)
    (spanned : spanning p.1 p.2 = some r) :
    (∀ n, n ≤ r.latest ↔ ∀ b ∈ w.samples, Readable b m → n ≤ clamp (high w.drift b m)) ∧
    (∀ n, r.latest < n ↔ ∃ b ∈ w.samples, Readable b m ∧ clamp (high w.drift b m) < n) ∧
    (∀ n, r.earliest < n ↔ ∀ a ∈ w.samples, Readable a m → clamp (low w.drift a m) < n) := by
  obtain ⟨⟨a, ha, ea⟩, ⟨b, hb, eb⟩, within, _⟩ := meet_some h
  have r' : r = ⟨clamp p.1, clamp p.2⟩ := by
    unfold spanning at spanned
    split at spanned
    · cases spanned
    · exact (Option.some.inj spanned).symm
  subst r'
  obtain ⟨x, hx, rx, rfl⟩ := mem_ranges.mp ha
  obtain ⟨y, hy, ry, rfl⟩ := mem_ranges.mp hb
  dsimp only at ea eb ⊢
  have up : ∀ t ∈ w.samples, Readable t m → clamp p.2 ≤ clamp (high w.drift t m) :=
    fun t ht rt => clamp_mono (within _ (mem_ranges.mpr ⟨t, ht, rt, rfl⟩)).2
  have down : ∀ t ∈ w.samples, Readable t m → clamp (low w.drift t m) ≤ clamp p.1 :=
    fun t ht rt => clamp_mono (within _ (mem_ranges.mpr ⟨t, ht, rt, rfl⟩)).1
  refine ⟨fun n => ⟨fun le t ht rt => Nat.le_trans le (up t ht rt), fun all => ?_⟩,
    fun n => ⟨fun lt => ⟨y, hy, ry, eb ▸ lt⟩, fun ⟨t, ht, rt, lt⟩ => ?_⟩,
    fun n => ⟨fun lt t ht rt => Nat.lt_of_le_of_lt (down t ht rt) lt, fun all => ?_⟩⟩
  · exact eb ▸ all y hy ry
  · exact Nat.lt_of_le_of_lt (up t ht rt) lt
  · exact ea ▸ all x hx rx

theorem leapPast_iff {w : Window} {m : Moment} {p : Int × Int} {r : Span}
    (h : meet (w.samples.filterMap (Taken.range · m w.drift)) = some p)
    (spanned : spanning p.1 p.2 = some r) : w.leaps.mayBePast r.latest ↔ LeapPast w m := by
  unfold Leaps.mayBePast LeapPast
  exact exists_congr fun c => and_congr_right fun _ => (ends_of h spanned).1 _

theorem serve_error {f : Floor.Floor} {raw : Span} :
    (∃ e, serve f raw = .error e) ↔
      (if f.regressed then raw.earliest else raw.latest) < f.earliest := by
  unfold serve Floor.hold Floor.peek
  generalize (if f.regressed then raw.earliest else raw.latest) = x
  by_cases h : x < f.earliest <;> simp [h]

theorem short_iff {w : Window} {f : Floor.Floor} {m : Moment} {p : Int × Int} {r : Span}
    (h : meet (w.samples.filterMap (Taken.range · m w.drift)) = some p)
    (spanned : spanning p.1 p.2 = some r) :
    (∃ e, serve f r = .error e) ↔ Short w f m := by
  rw [serve_error]
  unfold Short
  cases f.regressed with
  | true => exact (ends_of h spanned).2.2 _
  | false => exact (ends_of h spanned).2.1 _

/-! ## Which fault -/

/-- A suspend since the newest sample, E22, E23 and E55. -/
theorem suspended_faults {w : Window} {f : Floor.Floor} {m : Moment}
    (h : w.newest.moment.suspendedBefore m) : now w f m = .error .unsynchronized := by
  have unread : Taken.range w.newest m w.drift = none := by
    rw [taken_range]; exact ite_eq_right fun r => r.1 h
  simp [now, read_eq, unread, rangeFault, h]

/-- A step past the limit since the newest sample, E20, E21 and E60. -/
theorem jumped_faults {w : Window} {f : Floor.Floor} {m : Moment}
    (awake : ¬w.newest.moment.suspendedBefore m) (h : PastLimit w.newest.moment m) :
    now w f m = .error (.jumped (clampI64 (jump w.newest.moment m))) := by
  have unread : Taken.range w.newest m w.drift = none := by
    rw [taken_range]; exact ite_eq_right fun r => r.2 h
  simp [now, read_eq, unread, rangeFault, awake]

theorem readable_range {w : Window} {m : Moment} (h : Readable w.newest m) :
    Taken.range w.newest m w.drift = some (low w.drift w.newest m, high w.drift w.newest m) := by
  rw [taken_range]; exact ite_eq_left h

/-- Drift past the limit, E43 and E44. -/
theorem drift_faults {w : Window} {f : Floor.Floor} {m : Moment} (newest : Readable w.newest m)
    (h : PastDrift w) : now w f m = .error .drifted := by
  simp [now, read_eq, readable_range newest, (pastDrift_iff w).mp h]

/-- Ranges that don't meet. -/
theorem apart_faults {w : Window} {f : Floor.Floor} {m : Moment} (newest : Readable w.newest m)
    (h : Apart w m) : now w f m = .error .drifted := by
  cases past : breaksLimit w.samples <;>
    simp [now, read_eq, readable_range newest, past, (apart_iff newest).mpr h]

theorem meets {w : Window} {m : Moment} (newest : Readable w.newest m) (together : ¬Apart w m) :
    ∃ p, meet (w.samples.filterMap (Taken.range · m w.drift)) = some p := by
  cases met : meet (w.samples.filterMap (Taken.range · m w.drift)) with
  | none => exact absurd ((apart_iff newest).mp met) together
  | some p => exact ⟨p, rfl⟩

/-- A range too wide, E10. -/
theorem wide_faults {w : Window} {f : Floor.Floor} {m : Moment} (newest : Readable w.newest m)
    (drift : ¬PastDrift w) (together : ¬Apart w m) (h : Wide w m) :
    now w f m = .error .unsynchronized := by
  have past : breaksLimit w.samples = false := by
    simpa [pastDrift_iff] using drift
  obtain ⟨p, met⟩ := meets newest together
  have spanned := (wide_iff met).mpr h
  simp [now, read_eq, readable_range newest, past, met, spanned]

/-- With nothing wrong short of the leap and the floor, the read is where the
ranges meet, faulted if the leap may be past. -/
theorem spans {w : Window} {f : Floor.Floor} {m : Moment} (newest : Readable w.newest m)
    (drift : ¬PastDrift w) (together : ¬Apart w m) (narrow : ¬Wide w m) :
    ∃ r, read w m = (if w.leaps.mayBePast r.latest then .error .unsynchronized else .ok r) ∧
      (w.leaps.mayBePast r.latest ↔ LeapPast w m) ∧
      ((∃ e, serve f r = .error e) ↔ Short w f m) := by
  have past : breaksLimit w.samples = false := by
    simpa [pastDrift_iff] using drift
  obtain ⟨p, met⟩ := meets newest together
  cases spanned : spanning p.1 p.2 with
  | none => exact absurd ((wide_iff met).mp spanned) narrow
  | some r =>
    refine ⟨r, ?_, leapPast_iff met spanned, short_iff met spanned⟩
    simp [read_eq, readable_range newest, past, met, spanned]

/-- A leap that may be past, E25, E26 and E48. -/
theorem leap_faults {w : Window} {f : Floor.Floor} {m : Moment} (newest : Readable w.newest m)
    (drift : ¬PastDrift w) (together : ¬Apart w m) (narrow : ¬Wide w m) (h : LeapPast w m) :
    now w f m = .error .unsynchronized := by
  obtain ⟨r, got, leap, _⟩ := spans (f := f) newest drift together narrow
  simp [now, got, leap.mpr h]

/-- A reading short of the floor, E46. -/
theorem regressed_faults {w : Window} {f : Floor.Floor} {m : Moment}
    (newest : Readable w.newest m) (drift : ¬PastDrift w) (together : ¬Apart w m)
    (narrow : ¬Wide w m) (before : ¬LeapPast w m) (h : Short w f m) :
    ∃ short, now w f m = .error (.regressed short) := by
  obtain ⟨r, got, leap, short⟩ := spans (f := f) newest drift together narrow
  have answered : now w f m = serve f r := by
    simp [now, got, show ¬w.leaps.mayBePast r.latest from fun h => before (leap.mp h)]
  obtain ⟨e, he⟩ := short.mpr h
  rw [answered]
  unfold serve at he ⊢
  split at he
  · cases he
  · exact ⟨_, rfl⟩

/-- G13 at one call, both ways: `now` faults exactly when a violation is
detected. -/
theorem fault_iff {w : Window} {f : Floor.Floor} {m : Moment} :
    (∃ e, now w f m = .error e) ↔ Detected w f m := by
  unfold Detected
  by_cases newest : Readable w.newest m
  case neg =>
    refine ⟨fun _ => .inl newest, fun _ => ?_⟩
    by_cases awake : w.newest.moment.suspendedBefore m
    · exact ⟨_, suspended_faults awake⟩
    · exact ⟨_, jumped_faults awake (Classical.byContradiction fun near => newest ⟨awake, near⟩)⟩
  by_cases drift : PastDrift w
  · exact ⟨fun _ => .inr (.inl drift), fun _ => ⟨_, drift_faults newest drift⟩⟩
  by_cases apart : Apart w m
  · exact ⟨fun _ => .inr (.inr (.inl apart)), fun _ => ⟨_, apart_faults newest apart⟩⟩
  by_cases wide : Wide w m
  · exact ⟨fun _ => .inr (.inr (.inr (.inl wide))),
      fun _ => ⟨_, wide_faults newest drift apart wide⟩⟩
  by_cases leap : LeapPast w m
  · exact ⟨fun _ => .inr (.inr (.inr (.inr (.inl leap)))),
      fun _ => ⟨_, leap_faults newest drift apart wide leap⟩⟩
  by_cases short : Short w f m
  · obtain ⟨s, h⟩ := regressed_faults newest drift apart wide leap short
    exact ⟨fun _ => .inr (.inr (.inr (.inr (.inr short)))), fun _ => ⟨_, h⟩⟩
  refine ⟨fun ⟨e, he⟩ => ?_, fun h => ?_⟩
  · obtain ⟨r, got, past, floor⟩ := spans (f := f) newest drift apart wide
    have answered : now w f m = serve f r := by
      simp [now, got, show ¬w.leaps.mayBePast r.latest from fun h => leap (past.mp h)]
    exact absurd (floor.mp ⟨e, answered ▸ he⟩) short
  · rcases h with h | h | h | h | h | h
    · exact absurd newest h
    · exact absurd h drift
    · exact absurd h apart
    · exact absurd h wide
    · exact absurd h leap
    · exact absurd h short

/-! ## Over a clock's history -/

/-- The floor after the readings made so far. -/
def floorAfter (w : Window) (es : List Event) : Floor.Floor := Floor.after Floor.start (raws w es)

/-- What `now` answers at the moment `m`, after `pre`. -/
def answer (w : Window) (pre : List Event) (m : Moment) : Except ClockFault Span :=
  now (run w pre) (floorAfter w pre) m

theorem serve_ok {f : Floor.Floor} {raw r : Span} :
    serve f raw = .ok r ↔ (Floor.hold f raw).2 = .ok r := by
  unfold serve
  split <;> rename_i h <;> simp [h]

theorem answer_ok {w : Window} {pre : List Event} {m : Moment} {r : Span} :
    answer w pre m = .ok r ↔
      ∃ raw, (run w pre).read m = some raw ∧ (Floor.hold (floorAfter w pre) raw).2 = .ok r := by
  have same : (run w pre).read m = (read (run w pre) m).toOption := rfl
  unfold answer now
  rw [same]
  cases read (run w pre) m <;> simp [Except.toOption, serve_ok]

/-- The calls the clock serves readings to are exactly those `answer` gives
`Ok`: what's proved of `answer` is said of the clock the other guarantees are
about. -/
theorem calls_iff {h : History} {w : Window} {c : Call} :
    (h.clock w).calls c ↔ ∃ pre m p post, h.events = pre ++ .read m p :: post ∧
      c.inv ≤ p ∧ p ≤ c.ret ∧ answer w pre m = .ok c.reading := by
  constructor
  · rintro ⟨i, raw, p, hi, inv, ret, held⟩
    obtain ⟨il, ie⟩ := List.getElem?_eq_some_iff.mp hi
    have split : raws w h.events =
        (raws w h.events).take i ++ (raw, p) :: (raws w h.events).drop (i + 1) := by
      rw [← ie, List.getElem_cons_drop, List.take_append_drop]
    obtain ⟨pre, m, post, events, before, got⟩ := raws_split split
    refine ⟨pre, m, p, post, events, inv, ret, answer_ok.mpr ⟨raw, got, ?_⟩⟩
    unfold floorAfter
    rw [before]
    exact held
  · rintro ⟨pre, m, p, post, events, inv, ret, ok⟩
    obtain ⟨raw, got, held⟩ := answer_ok.mp ok
    have split : raws w h.events = raws w pre ++ (raw, p) :: raws (run w pre) post := by
      rw [events, raws_append]
      simp only [raws, got]
    refine ⟨(raws w pre).length, raw, p, ?_, inv, ret, ?_⟩
    · rw [split, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    · rw [split, List.take_left]
      exact held

/-- G13, `now`: a call that reads the clock in a state with a detected
violation gets a fault, and no reading. -/
theorem ntp_fault_on_detection {w : Window} {pre : List Event} {m : Moment}
    (h : Detected (run w pre) (floorAfter w pre) m) : ∃ e, answer w pre m = .error e :=
  fault_iff.mpr h

/-- A pass of a wait that reads the clock after `pre`, at the moment `m`: it
took its moment during the call, and got what `now` answers there. -/
def ReadsAt (h : History) (w : Window) (c : Polled ClockFault) (pre : List Event) (m : Moment) :
    Prop :=
  ∃ p post, h.events = pre ++ .read m p :: post ∧ c.inv ≤ p ∧ p ≤ c.ret ∧
    c.result = answer w pre m

/-- A pass of a wait that reads the clock's history. -/
def Reads (h : History) (w : Window) (c : Polled ClockFault) : Prop := ∃ pre m, ReadsAt h w c pre m

/-- What a pass gets `Ok` is a reading the clock serves, so these are the
calls `History.clock`'s waits make. -/
theorem reads_served {h : History} {w : Window} {c : Polled ClockFault} {r : Span}
    (reads : Reads h w c) (ok : c.result = .ok r) : (h.clock w).calls ⟨c.inv, c.ret, r⟩ := by
  obtain ⟨pre, m, p, post, events, inv, ret, result⟩ := reads
  exact calls_iff.mpr ⟨pre, m, p, post, events, inv, ret, result ▸ ok⟩

/-- G13, a pending wait: when it reaches a pass that reads a detected
violation, it resolves there with the fault, whatever the clock answers
after. -/
theorem ntp_wait_faults {h : History} {w : Window} {pre : List Event} {m : Moment} {r : Span}
    {before later : List (Polled ClockFault)} {b : Polled ClockFault}
    (pending : ∀ a ∈ before, ∃ e, a.result = .ok e ∧ e.earliest ≤ r.latest)
    (reads : ReadsAt h w b pre m) (detected : Detected (run w pre) (floorAfter w pre) m) :
    ∃ e, b.result = .error e ∧ wait r (before ++ b :: later) = some b := by
  obtain ⟨e, he⟩ := ntp_fault_on_detection detected
  obtain ⟨_, _, _, _, _, result⟩ := reads
  have fault : b.result = .error e := result.trans he
  refine ⟨e, fault, wait_iff.mpr ⟨?_, before, later, rfl, pending⟩⟩
  rw [fault]
  rfl

/-- G13, a wait never resolves `Ok` from such a state or after it: one that
does, among calls that include it, had resolved before reaching it. -/
theorem ntp_no_ok_from_fault {h : History} {w : Window} {pre : List Event} {m : Moment}
    {r e : Span} {before later : List (Polled ClockFault)} {b c : Polled ClockFault}
    (reads : ReadsAt h w b pre m) (detected : Detected (run w pre) (floorAfter w pre) m)
    (resolved : wait r (before ++ b :: later) = some c) (ok : c.result = .ok e) :
    wait r before = some c := by
  obtain ⟨f, hf⟩ := ntp_fault_on_detection detected
  obtain ⟨_, _, _, _, _, result⟩ := reads
  exact no_ok_after_fault (result.trans hf) resolved ok

/-! ## What lasts -/

theorem run_reads {w : Window} {es : List Event} (reads : ∀ e ∈ es, ∃ m p, e = .read m p) :
    run w es = w := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨m, p, rfl⟩ := reads e List.mem_cons_self
    exact ih fun x hx => reads x (List.mem_cons_of_mem _ hx)

/-- A window past the drift limit faults every read until a sync. -/
theorem drift_stays {w : Window} {es : List Event} {m : Moment}
    (reads : ∀ e ∈ es, ∃ m p, e = .read m p) (h : PastDrift w) : ∃ e, answer w es m = .error e :=
  ntp_fault_on_detection (.inr (.inl (by rwa [run_reads reads])))

/-- A faulted floor stays faulted over raw readings that haven't begun at it. -/
theorem latch_stays {f : Floor.Floor} {es : List Floor.Read} (latched : f.regressed = true)
    (short : ∀ x ∈ es, x.1.earliest < f.earliest) : Floor.after f es = f := by
  induction es with
  | nil => rfl
  | cons x rest ih =>
    have held : (Floor.hold f x.1).1 = f := by
      have := short x List.mem_cons_self
      cases f
      simp_all [Floor.hold, Floor.peek]
    unfold Floor.after
    rw [List.foldl_cons, held]
    exact ih fun y hy => short y (List.mem_cons_of_mem _ hy)

/-! ## Syncs -/

/-- A sync that fails before `take`: `agree` gives nothing exactly when an
answer faulted as it was aged, there are fewer than three, or no point has a
majority. Then it builds no clock, and leaves a built one's window alone,
since it isn't in its history. -/
theorem agree_none_iff {α : Type} {heed : List α → List α}
    {answers : List (Option (Sample.Sample × Option α))} {es : List Edge} {m : Moment}
    (valid : ∀ a ∈ answers.filterMap id, a.1.Valid) (sorted : es.Pairwise Edge.Le)
    (perm : es.Perm (edges (ranges (answers.filterMap id)))) :
    agree heed answers es m = none ↔ (∃ a ∈ answers, a = none) ∨
      (answers.filterMap id).length < minAnswers ∨
      ∀ p, coverage (ranges (answers.filterMap id)) p <
        majority (ranges (answers.filterMap id)) := by
  unfold agree
  by_cases all : answers.all (·.isSome) = true
  case neg =>
    have faulted : ∃ a ∈ answers, a = none := by
      simpa using all
    simp [all, faulted]
  have none_faulted : ¬∃ a ∈ answers, a = none := by
    rintro ⟨a, ha, rfl⟩
    have := List.all_eq_true.mp all _ ha
    cases this
  simp only [all, ↓reduceIte, none_faulted, false_or]
  by_cases few : (answers.filterMap id).length < minAnswers
  · simp [vote_too_few few, few]
  have enough := Nat.le_of_not_lt few
  have disagree := vote_disagree_iff (heed := heed) valid sorted perm enough
  simp only [few, false_or]
  rw [← disagree]
  cases v : vote heed (answers.filterMap id) es with
  | ok _ => simp
  | error x =>
    cases x with
    | disagree => simp
    | tooFewAnswers n =>
      unfold vote at v
      rw [ite_eq_right few] at v
      split at v <;> cases v

/-- A sync `take` refuses leaves the samples as they were. -/
theorem take_refused {w : Window} {s : Take.Synced}
    (h : (take w s).2 = .unsynchronized ∨ (take w s).2 = .faulted) :
    (take w s).1.samples = w.samples := by
  unfold take at h ⊢
  split
  · rfl
  · rename_i judged
    rw [judged] at h
    dsimp only at h
    split
    · rfl
    · rename_i ranged
      rw [ranged] at h
      dsimp only at h
      split at h <;> rcases h with h | h <;> cases h

/-- A sync that faults `Drifted` either leaves a window that faults on every
read, or absorbs it: the window restarts from the fresh sample alone. -/
theorem take_drifted {w : Window} {s : Take.Synced} (h : (take w s).2 = .drifted) :
    PastDrift (take w s).1 ∨ (take w s).1.older = [] ∧ (take w s).1.newest = s.taken := by
  rw [pastDrift_iff]
  unfold take at h ⊢
  split
  · rename_i judged
    rw [judged] at h
    cases h
  · rename_i leaps cleared judged
    rw [judged] at h
    dsimp only at h
    split
    · rename_i ranged
      rw [ranged] at h
      cases h
    · rename_i ours ranged
      rw [ranged] at h
      dsimp only at h ⊢
      split at h
      · rename_i why
        unfold Window.next at why ⊢
        split
        · exact .inr ⟨rfl, rfl⟩
        · rename_i kept
          rw [ite_eq_right kept] at why
          simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, not_or, not_and,
            Bool.not_eq_true, Bool.not_eq_false] at why kept
          refine .inl ?_
          rcases why with why | why
          · rw [Bool.or_eq_false_iff] at why
            exact kept.2 why.1
          · exact why
      · cases h

/-! ## Examples

A state for each fault, each reached from a clock a sync built. -/

/-- A sample with bound `bound` and offset `offset`, taken at `at` ns by both
clocks. -/
private def sample (offset bound at_ : Int) : Taken.Taken := ⟨⟨offset, bound⟩, at' at_ at_ 0⟩

private def synced (offset bound at_ : Int) (leap : Option Across.Second := none) : Take.Synced :=
  ⟨sample offset bound at_, 0, 0, leap⟩

private def built : Window := ⟨[], sample 0 1000 5000000000, ⟨none, none⟩⟩

example : taking (synced 0 1000 5000000000) = some built := rfl

/-- A suspend of 500 ns. -/
private def woken : Moment := ⟨6000000000, 6000000000, 0, 6000000000, 500, 500⟩

example : answer built [] woken = .error .unsynchronized :=
  suspended_faults (w := built) (by decide)
example : ∃ e, answer built [] woken = .error e := ntp_fault_on_detection (by decide)

/-- The system clock steps a second on. -/
private def stepped : Moment := ⟨7000000000, 6000000000, 0, 6000000000, 0, 0⟩

example : answer built [] stepped = .error (.jumped 1000000000) :=
  jumped_faults (w := built) (by decide) (by decide)

/- Stepped back, it reads again with no sync. -/
example : ∃ r, answer built [.read stepped 1] (at' 6000000000 6000000000 0) = .ok r := ⟨_, rfl⟩

/-- A second sample 4 ms of a second off the first, the system clock stepped
5 ms between them so their ranges still meet: past the drift limit, E43. -/
private def drifted : List Event :=
  [.sync 0 0 ⟨⟨⟨-1000000, 1000⟩, ⟨6005000000, 6000000000, 0, 6000000000, 0, 0⟩⟩, 0, 0, none⟩]

private def later : Moment := ⟨6105000000, 6100000000, 0, 6100000000, 0, 0⟩

example : answer built drifted later = .error .drifted :=
  drift_faults (w := run built drifted) (by decide) (by decide)
example : ∃ e, answer (run built drifted) [.read later 1] later = .error e :=
  drift_stays (by simp) (by decide)

/-- A second sample a second off the first: the ranges don't meet, and the
rate between them is past the limit. -/
private def apart : List Event := [.sync 0 0 (synced 1000000000 1000 6000000000)]

private def after : Moment := at' 6100000000 6100000000 0

example : answer built apart after = .error .drifted :=
  apart_faults (w := run built apart) (by decide) (by decide)

/-- A bound of 2 s, E10. -/
private def wide : Window := ⟨[], sample 0 2000000000 5000000000, ⟨none, none⟩⟩

example : taking (synced 0 2000000000 5000000000) = some wide := rfl
example : answer wide [] after = .error .unsynchronized :=
  wide_faults (w := wide) (by decide) (by decide) (by decide) (by decide)

/-- A leap pending at the end of the tenth second. -/
private def leaping : Window :=
  ⟨[], sample 0 1000 5000000000, ⟨some ⟨10000000000, .inserted⟩, none⟩⟩

private def lastSecond : Moment := at' 9000000000 9000000000 0

example : taking (synced 0 1000 5000000000 (some ⟨10000000000, .inserted⟩)) = some leaping := rfl
example : answer leaping [] lastSecond = .error .unsynchronized :=
  leap_faults (w := leaping) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- A reading, then a sample half a second behind, which restarts the window:
the next reading ends short of the floor, E46. -/
private def behind : List Event :=
  [.read (at' 5000000000 5000000000 0) 1, .sync 2 2 (synced (-500000000) 1000 5000000000)]

private def caughtUp : Moment := at' 5100000000 5100000000 0

example : ∃ short, answer built behind caughtUp = .error (.regressed short) :=
  regressed_faults (w := run built behind) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

example : Floor.after ⟨10, true⟩ [(⟨5, 20⟩, 1)] = ⟨10, true⟩ := latch_stays rfl (by simp)

/- `fault_iff`, the other way: a state with nothing detected. -/
example : ¬Detected built Floor.start (at' 5000000000 5000000000 0) := by decide

/-- A wait sleeps on the first reading, reads the suspend, and ends there
though the clock reads again after a sync. -/
private def suspendedHistory : History :=
  ⟨0, 0, synced 0 1000 5000000000,
    [.read (at' 5000000000 5000000000 0) 1, .read woken 3,
      .sync 4 4 ⟨⟨⟨0, 1000⟩, ⟨8000000000, 8000000000, 0, 8000000000, 500, 500⟩⟩, 0, 0, none⟩,
      .read ⟨9000000000, 9000000000, 0, 9000000000, 500, 500⟩ 5]⟩

private def first : Polled ClockFault := ⟨1, 2, .ok ⟨4999999000, 5000001000⟩⟩
private def faulted : Polled ClockFault := ⟨3, 3, .error .unsynchronized⟩
private def recovered : Polled ClockFault := ⟨5, 5, .ok ⟨8999498749, 9000501251⟩⟩

private theorem reads_first : ReadsAt suspendedHistory built first []
    (at' 5000000000 5000000000 0) := ⟨1, _, rfl, by decide, by decide, rfl⟩

private theorem reads_faulted : ReadsAt suspendedHistory built faulted
    [.read (at' 5000000000 5000000000 0) 1] woken := ⟨3, _, rfl, by decide, by decide, rfl⟩

example : ReadsAt suspendedHistory built recovered (suspendedHistory.events.take 3)
    ⟨9000000000, 9000000000, 0, 9000000000, 500, 500⟩ :=
  ⟨5, _, rfl, by decide, by decide, rfl⟩

example : ∃ e, faulted.result = .error e ∧
    wait ⟨0, 8000000000⟩ [first, faulted, recovered] = some faulted :=
  ntp_wait_faults (before := [first])
    (fun a ha => by
      rw [List.mem_singleton] at ha
      exact ha ▸ ⟨_, rfl, by decide⟩) reads_faulted (by decide)

/- A wait that had resolved before the fault, `ntp_no_ok_from_fault`. -/
example : wait ⟨0, 10⟩ [first] = some first :=
  ntp_no_ok_from_fault (later := []) (e := ⟨4999999000, 5000001000⟩) reads_faulted
    (by decide) rfl rfl

example : (suspendedHistory.clock built).calls ⟨1, 2, ⟨4999999000, 5000001000⟩⟩ :=
  reads_served (c := first) ⟨_, _, reads_first⟩ rfl

/- `agree_none_iff`: an answer that faulted, two answers, and three that
don't overlap. -/
private def m₀ : Moment := at' 0 0 0

example : agree (α := Unit) id [some (⟨0, 1⟩, none), some (⟨0, 1⟩, none), none] [] m₀ = none := by
  decide
example : agree (α := Unit) id [some (⟨0, 1⟩, none), some (⟨0, 1⟩, none)]
    [⟨-1, false⟩, ⟨-1, false⟩, ⟨1, true⟩, ⟨1, true⟩] m₀ = none :=
  (agree_none_iff (by unfold Sample.Sample.Valid; decide) (by unfold Edge.Le; decide)
    (by decide)).mpr (.inr (.inl (by decide)))
example : agree (α := Unit) id [some (⟨0, 1⟩, none), some (⟨10, 1⟩, none), some (⟨20, 1⟩, none)]
    [⟨-1, false⟩, ⟨1, true⟩, ⟨9, false⟩, ⟨11, true⟩, ⟨19, false⟩, ⟨21, true⟩] m₀ = none := by
  decide

/- `take_refused`: a sync that may span the leap's last second. -/
example : (take leaping ⟨sample 0 1000 6000000000, 0, 9500000000, none⟩).1.samples =
    leaping.samples :=
  take_refused (.inl (by decide))

/- `take_drifted`, both ways: a sample a second off is kept, and faults every
read; one half a second off, at the same moment, restarts the window. -/
example : PastDrift (take built (synced 1000000000 1000 6000000000)).1 ∨
    (take built (synced 1000000000 1000 6000000000)).1.older = [] ∧
      (take built (synced 1000000000 1000 6000000000)).1.newest = sample 1000000000 1000 6000000000 :=
  take_drifted (by decide)
example : (take built (synced 1000000000 1000 6000000000)).1.older ≠ [] := by decide
example : (take built (synced (-500000000) 1000 5000000000)).2 = .drifted ∧
    (take built (synced (-500000000) 1000 5000000000)).1.older = [] := by
  decide

end BoundedClock.Fault
