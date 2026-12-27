import BoundedClock.Now
import BoundedClock.Vote
import BoundedClock.Guarantees
import BoundedClock.Aged

/-!
# The bracket, end to end

G2 for a clock synced over NTP or NTS, from the answers of each sync in the
window to the reading `Sampled::now` returns: `measure` bounds each answer's
offset, `Answer::aged` moves it to the moment the sync stores its sample,
`vote` keeps the actual offset, `Taken::range` reads each stored sample at
the call's moment, and where the ranges meet `spanning` clamps into the
reading.
-/

namespace BoundedClock.Bracket

open Sample Drift Taken Measured Meet Now Select Vote

/-- An honest answer, as `agree` takes it: an exchange sent at `sent`, with
actual time `τ₀` then, its server stamps resolved by `from_ntp` and its
server within what its header claims (A2, A3, A8); `measure`'s sample of it;
and that sample aged to `stamped` under A5 and A6, with actual time `τ` at
`stamped`. A pause during the exchange leaves `t4` short by `missed`, no more
than the pause between the two moments, so `honest` is asked of the `t4` that
would have counted it. -/
structure Answered (stamped : Taken.Moment) (τ : Int) (s : Sample) where
  x : Ntp.Exchange
  sent : Taken.Moment
  delay : Nat
  dispersion : Nat
  n : Nat
  r2 : Int
  r3 : Int
  τ₀ : Int
  t1 : x.t1 = sent.wall
  received : 0 ≤ x.t4 ∧ x.t4 ≤ u64Max
  t2 : x.t2 = Ntp.fromNtp r2 x.t1
  t3 : x.t3 = Ntp.fromNtp r3 x.t1
  words : delay < 4294967296 ∧ dispersion < 4294967296
  a6 : A6 sent stamped τ₀ τ
  missed : Int
  short : 0 ≤ missed ∧ missed ≤ a6.pause
  honest : Ntp.Honest { x with t4 := x.t4 + missed } 1 (Ntp.claimW n)
    (Ntp.claimC delay dispersion n) (τ₀ - sent.wall)
  measured : Sample
  measures : Ntp.sample x delay dispersion n = some measured
  valid : sent.Valid ∧ stamped.Valid
  later : sent.unslewed ≤ stamped.unslewed
  a5 : ¬sent.suspendedBefore stamped → A5 (stamped.unslewed - sent.unslewed) a6.counted
  seen : ¬sent.suspendedBefore stamped → a6.Seen (drift (stamped.unslewed - sent.unslewed))
  fits : i64Min ≤ τ - stamped.wall ∧ τ - stamped.wall ≤ i64Max
  aged : Aged.aged measured sent stamped = some s

/-- An honest answer's aged range holds the actual offset at `stamped`. -/
theorem answered_holds {stamped : Taken.Moment} {τ : Int} {s : Sample}
    (a : Answered stamped τ s) : InRange s (τ - stamped.wall) := by
  have sent := a.valid.1
  unfold Taken.Moment.Valid at sent
  obtain ⟨valid, lower, upper⟩ := Ntp.sample_reaches ⟨by rw [a.t1]; omega, by rw [a.t1]; omega⟩
    a.received a.t2 a.t3 a.words a.honest a.measures
  exact Aged.aged_contains_short valid a.valid.1 a.valid.2 a.later a.a6 a.a5 a.seen a.short a.fits
    lower upper a.aged

/-- `vote`'s sample holds the offset every honest range does, when fewer than
half the answers are false (A2). -/
theorem votes_hold {α : Type} {heed : List α → List α} {marked : List ((Sample × Option α) × Bool)}
    {es : List Edge} {θ : Int} (valid : ∀ a ∈ marked, a.1.1.Valid)
    (enough : minAnswers ≤ marked.length) (sorted : es.Pairwise Edge.Le)
    (perm : es.Perm (edges (ranges (marked.map (·.1)))))
    (a2 : marked.length < 2 * marked.countP (·.2))
    (honest : ∀ a ∈ marked, a.2 = true → InRange a.1.1 θ) :
    ∃ v, vote heed (marked.map (·.1)) es = .ok v ∧ InRange v.sample θ := by
  refine vote_contains valid enough sorted perm ⟨?_, fun a ha hh => ?_⟩
  · simp only [majority, List.map_map, List.length_map, List.countP_map]
    have : marked.countP ((·.2) ∘ fun a : (Sample × Option α) × Bool => (range a.1.1, a.2)) =
        marked.countP (·.2) := rfl
    omega
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact covers_range.mpr (honest b hb hh)

/-- A sync's step: when fewer than half its answers are false (A2) and each
honest one is `Answered`, `vote`'s sample holds the actual offset at the
moment the sync stores it. -/
theorem sync_holds {α : Type} {heed : List α → List α} {marked : List ((Sample × Option α) × Bool)}
    {es : List Edge} {stamped : Taken.Moment} {τ : Int} (valid : ∀ a ∈ marked, a.1.1.Valid)
    (enough : minAnswers ≤ marked.length) (sorted : es.Pairwise Edge.Le)
    (perm : es.Perm (edges (ranges (marked.map (·.1)))))
    (a2 : marked.length < 2 * marked.countP (·.2))
    (honest : ∀ a ∈ marked, a.2 = true → Nonempty (Answered stamped τ a.1.1)) :
    ∃ v, vote heed (marked.map (·.1)) es = .ok v ∧ InRange v.sample (τ - stamped.wall) :=
  votes_hold valid enough sorted perm a2 fun a ha hh =>
    let ⟨answered⟩ := honest a ha hh
    answered_holds answered

/-- The stored sample `t` is `vote`'s from a sync at its moment that meets
`sync_holds`, with actual time `τ` at that moment. -/
def Synced (t : Taken) (τ : Int) : Prop :=
  ∃ (α : Type) (heed : List α → List α) (marked : List ((Sample × Option α) × Bool))
    (es : List Edge) (v : Vote.Vote α),
    (∀ a ∈ marked, a.1.1.Valid) ∧ minAnswers ≤ marked.length ∧ es.Pairwise Edge.Le ∧
    es.Perm (edges (ranges (marked.map (·.1)))) ∧ marked.length < 2 * marked.countP (·.2) ∧
    (∀ a ∈ marked, a.2 = true → Nonempty (Answered t.moment τ a.1.1)) ∧
    vote heed (marked.map (·.1)) es = .ok v ∧ t.sample = v.sample

theorem synced_holds {t : Taken} {τ : Int} (h : Synced t τ) : InRange t.sample (τ - t.moment.wall) := by
  obtain ⟨_, _, _, _, v, valid, enough, sorted, perm, a2, honest, hv, hs⟩ := h
  obtain ⟨v', hv', held⟩ := sync_holds valid enough sorted perm a2 honest
  rw [hv] at hv'
  cases hv'
  rw [hs]
  exact held

/-- G1 and G2, end to end, for a clock synced over NTP or NTS: when every
sample in the window is a sync's that meets A2, A3, A5 and A8, each read at
the call's moment `m` rests on A5, A6 and A11 since, the rate is steady
across the window (A11), and actual time at `m` is a `Nanos` (A9) at an
instant during the call, a reading `Sampled::now` returns is well formed
and brackets actual time. `τ` counts the timescale the window's samples are
on, which A5 and A11 are asked of: at a UTC leap, actual time leaves it, and
`Across.bracketed_across` shows no reading is served from it then. -/
theorem bracketed {older : List Taken} {newest : Taken} {m : Taken.Moment} {past : Nat → Bool}
    {q num den τ₁ : Int} {τ : Taken → Int} {τi : Nat → Nat} {c : Guarantees.Call}
    (hq : 0 < q) (hd : 0 < den) (held : ∀ s ∈ window older newest, Held q s (τ s))
    (steady : Steady q τ num den (window older newest))
    (synced : ∀ t ∈ window older newest, ∃ τ₀, Synced t τ₀ ∧
      Nonempty (Read (of (window older newest)) num den t m τ₀ τ₁))
    (nanos : 0 ≤ τ₁ ∧ τ₁ ≤ u64Max) (valid : m.Valid)
    (during : ∃ i, c.inv ≤ i ∧ i ≤ c.ret ∧ τi i = τ₁.toNat)
    (call : now older newest m past = some c.reading) :
    Guarantees.WellFormed c ∧ Guarantees.Bracketed τi c := by
  refine ⟨now_wellFormed call, ?_⟩
  obtain ⟨i, inv, ret, hi⟩ := during
  refine ⟨i, inv, ret, ?_⟩
  rw [hi]
  refine now_brackets_measured hq hd held steady (fun t ht => ?_) nanos valid call
  obtain ⟨τ₀, s, rd⟩ := synced t ht
  exact ⟨τ₀, rd, synced_holds s⟩

/-- `Answered`'s hypotheses are met by an answer with a real pause: 5 ms pass
after the request that only the system clock counts, then the server stamps
its reply. `t4` misses all of them, and the aged sample holds the actual
offset. -/
theorem a_pause_meets_every_hypothesis :
    ∃ a : Answered ⟨5000000, 0, 0, 0, 0, 0⟩ 5000000 ⟨0, 5000955⟩,
      a.missed = 5000000 ∧ a.a6.pause = 5000000 :=
  ⟨{ x := ⟨0, 5000000, 5000000, 0⟩, sent := at' 0 0 0, delay := 0, dispersion := 0, n := 20,
     r2 := 2208988800 * 4294967296 + 21474837, r3 := 2208988800 * 4294967296 + 21474837, τ₀ := 0,
     t1 := rfl, received := by decide, t2 := by decide, t3 := by decide, words := by decide,
     a6 := ⟨0, 5000000, 0, 5000000, 0, by decide, by decide, by decide, by decide, by decide⟩,
     missed := 5000000, short := by decide,
     honest := ⟨5000000, 5000000, 5000000, 5000000, by decide, by decide, by decide, by decide,
       by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
     measured := ⟨5000000, 955⟩, measures := by decide,
     valid := by unfold Taken.Moment.Valid; decide, later := by decide,
     a5 := fun _ => by simp only [A5, ρ]; decide, seen := fun _ => .inr (by decide),
     fits := by decide, aged := by decide },
   rfl, rfl⟩

end BoundedClock.Bracket
