/-!
# The month a leap second ends

`ntp/leap.rs`: `end_of_month` is Howard Hinnant's `civil_from_days` and
`days_from_civil` run together, over years that start on 1 March, and
`leap_at` notes a leap second from it. The calendar it is checked against is
`monthStart`: month lengths and the Gregorian leap rule, counted from January
1970.

In `u64` the result fits only for times before July 2554, `fitsBefore`; from
then on the multiplication saturates, `monthEndOf`.
-/

namespace BoundedClock.Leap

def second : Nat := 1000000000

def day : Nat := 86400 * second

def leapYear (y : Nat) : Prop := y % 4 = 0 ∧ (y % 100 ≠ 0 ∨ y % 400 = 0)

instance (y : Nat) : Decidable (leapYear y) := by unfold leapYear; infer_instance

/-- Days in month `m`, 1 to 12, of year `y`. -/
def monthLength (y m : Nat) : Nat :=
  if m = 2 then (if leapYear y then 29 else 28)
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

/-- The first day, counted from 1 January 1970, of the month `k` months after
January 1970. -/
def monthStart : Nat → Nat
  | 0 => 0
  | k + 1 => monthStart k + monthLength (1970 + k / 12) (k % 12 + 1)

/-- Days from 1 March of an era's first year to 1 March of its year `y`. -/
def yearStart (y : Nat) : Nat := 365 * y + y / 4 - y / 100

/-- Days from 1 March to the first of the month `mp` months after it. -/
def marchStart (mp : Nat) : Nat := (153 * mp + 2) / 5

def yearOfEra (ofEra : Nat) : Nat :=
  (ofEra - ofEra / 1460 + ofEra / 36524 - ofEra / 146096) / 365

/-- `end_of_month`, in nanoseconds. -/
def endOfMonth (nanos : Nat) : Nat :=
  let days := nanos / day + 719468
  let era := days / 146097
  let ofEra := days % 146097
  let yoe := yearOfEra ofEra
  let ofYear := ofEra - yearStart yoe
  let month := (5 * ofYear + 2) / 153
  let year := era * 400 + yoe
  let next := if month = 11 then (year + 1, 0) else (year, month + 1)
  let first :=
    next.1 / 400 * 146097 + 365 * (next.1 % 400) + next.1 % 400 / 4 - next.1 % 400 / 100
      + (153 * next.2 + 2) / 5
  (first - 719468) * day

/-- The first day of March-month `j`, counted from March of year 0. -/
def shiftStart (j : Nat) : Nat := j / 12 / 400 * 146097 + yearStart (j / 12 % 400) + marchStart (j % 12)

theorem shiftStart_of (year mp : Nat) (h : mp < 12) :
    shiftStart (12 * year + mp) = year / 400 * 146097 + yearStart (year % 400) + marchStart mp := by
  unfold shiftStart
  have h1 : (12 * year + mp) / 12 = year := by omega
  have h2 : (12 * year + mp) % 12 = mp := by omega
  rw [h1, h2]

theorem february (year : Nat) :
    (year + 1) / 400 * 146097 + yearStart ((year + 1) % 400) =
      year / 400 * 146097 + yearStart (year % 400) + marchStart 11 +
        monthLength (year + 1) 2 := by
  have m : marchStart 11 = 337 := by decide
  rw [m]
  unfold monthLength leapYear yearStart
  simp only [↓reduceIte]
  split <;> omega

theorem shiftStart_step (j : Nat) :
    shiftStart (j + 1) = shiftStart j +
      monthLength (j / 12 + if j % 12 < 10 then 0 else 1)
        (if j % 12 < 10 then j % 12 + 3 else j % 12 - 9) := by
  obtain ⟨year, mp, hmp, rfl⟩ : ∃ year mp, mp < 12 ∧ j = 12 * year + mp :=
    ⟨j / 12, j % 12, by omega, by omega⟩
  have hy : (12 * year + mp) / 12 = year := by omega
  have hm : (12 * year + mp) % 12 = mp := by omega
  rw [hy, hm]
  by_cases last : mp = 11
  · subst last
    have next : 12 * year + 11 + 1 = 12 * (year + 1) + 0 := by omega
    rw [next, shiftStart_of _ 0 (by omega), shiftStart_of _ 11 (by omega)]
    have z : marchStart 0 = 0 := by decide
    rw [z, Nat.add_zero]
    exact february year
  · rw [Nat.add_assoc, shiftStart_of _ (mp + 1) (by omega), shiftStart_of _ mp hmp]
    have : mp = 0 ∨ mp = 1 ∨ mp = 2 ∨ mp = 3 ∨ mp = 4 ∨ mp = 5 ∨ mp = 6 ∨ mp = 7 ∨ mp = 8 ∨
        mp = 9 ∨ mp = 10 := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      simp [marchStart, monthLength]

theorem shiftStart_mono {a b : Nat} (h : a ≤ b) : shiftStart a ≤ shiftStart b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [shiftStart_step]; omega

/-- January 1970 is March-month 23638, and `monthStart` is `shiftStart` from
there. -/
theorem shiftStart_monthStart (k : Nat) : shiftStart (23638 + k) = monthStart k + 719468 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have step : shiftStart (23638 + (k + 1)) = shiftStart (23638 + k + 1) := rfl
    have year : ((23638 + k) / 12 + if (23638 + k) % 12 < 10 then 0 else 1) = 1970 + k / 12 := by
      split <;> omega
    have month : (if (23638 + k) % 12 < 10 then (23638 + k) % 12 + 3 else (23638 + k) % 12 - 9) =
        k % 12 + 1 := by
      split <;> omega
    rw [step, shiftStart_step, ih, year, month, monthStart]
    omega

def yearEnd (y : Nat) : Nat := if y = 399 then 146097 else yearStart (y + 1)

theorem march_of_year {y : Nat} (hy : y < 400) :
    365 * y ≤ yearStart y - yearStart y / 1460 + yearStart y / 36524 - yearStart y / 146096 ∧
    (yearEnd y - 1) - (yearEnd y - 1) / 1460 + (yearEnd y - 1) / 36524 -
      (yearEnd y - 1) / 146096 < 365 * (y + 1) := by
  revert y
  set_option maxRecDepth 10000 in decide

theorem numerator_mono {a b : Nat} (h : a ≤ b) (hb : b < 146097) :
    a - a / 1460 + a / 36524 - a / 146096 ≤ b - b / 1460 + b / 36524 - b / 146096 := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    refine Nat.le_trans (ih (by omega)) ?_
    omega

theorem some_year (ofEra : Nat) (h : ofEra < 146097) :
    ∃ y, y < 400 ∧ yearStart y ≤ ofEra ∧ ofEra < yearEnd y := by
  have search : ∀ n, n < 400 → ofEra < yearEnd n →
      ∃ y, y < 400 ∧ yearStart y ≤ ofEra ∧ ofEra < yearEnd y := by
    intro n
    induction n with
    | zero => intro _ hi; exact ⟨0, by omega, by simp [yearStart], hi⟩
    | succ n ih =>
      intro hn hi
      by_cases lo : yearStart (n + 1) ≤ ofEra
      · exact ⟨n + 1, hn, lo, hi⟩
      · refine ih (by omega) ?_
        unfold yearEnd
        rw [ite_eq_right (by omega)]
        omega
  exact search 399 (by omega) (by simpa [yearEnd] using h)

/-- `year_of_era` is the year of the era the day falls in. -/
theorem yearOfEra_spec (ofEra : Nat) (h : ofEra < 146097) :
    yearOfEra ofEra < 400 ∧ yearStart (yearOfEra ofEra) ≤ ofEra ∧
      ofEra < yearEnd (yearOfEra ofEra) := by
  obtain ⟨y, hy, lo, hi⟩ := some_year ofEra h
  have edges := march_of_year hy
  have below := numerator_mono lo h
  have last : yearEnd y ≤ 146097 := by
    unfold yearEnd yearStart
    split <;> omega
  have above := numerator_mono (a := ofEra) (b := yearEnd y - 1) (by omega) (by omega)
  have is : yearOfEra ofEra = y := by
    unfold yearOfEra
    omega
  rw [is]
  exact ⟨hy, lo, hi⟩

theorem yearEnd_next (era y : Nat) (hy : y < 400) :
    (era * 400 + y + 1) / 400 * 146097 + yearStart ((era * 400 + y + 1) % 400) =
      era * 146097 + yearEnd y := by
  unfold yearEnd
  split
  · rename_i h
    subst h
    have d : (era * 400 + 399 + 1) / 400 = era + 1 := by omega
    have m : (era * 400 + 399 + 1) % 400 = 0 := by omega
    rw [d, m]
    simp only [yearStart]
    omega
  · have d : (era * 400 + y + 1) / 400 = era := by omega
    have m : (era * 400 + y + 1) % 400 = y + 1 := by omega
    rw [d, m]

/-- `end_of_month` is the first day of the month after the March-month the day
falls in. -/
theorem endOfMonth_shift (nanos : Nat) :
    ∃ j, shiftStart j ≤ nanos / day + 719468 ∧ nanos / day + 719468 < shiftStart (j + 1) ∧
      endOfMonth nanos = (shiftStart (j + 1) - 719468) * day := by
  generalize hd : nanos / day + 719468 = days
  have hofEra : days % 146097 < 146097 := Nat.mod_lt _ (by omega)
  obtain ⟨hy, lo, hi⟩ := yearOfEra_spec _ hofEra
  generalize hyoe : yearOfEra (days % 146097) = yoe at hy lo hi
  generalize hof : days % 146097 - yearStart yoe = ofYear
  generalize hmonth : (5 * ofYear + 2) / 153 = month
  have short : ofYear < 366 := by
    unfold yearEnd yearStart at hi
    unfold yearStart at hof lo
    split at hi <;> omega
  have months : month < 12 ∧ marchStart month ≤ ofYear ∧ ofYear < marchStart (month + 1) := by
    unfold marchStart
    omega
  have dy : (days / 146097 * 400 + yoe) / 400 = days / 146097 := by omega
  have my : (days / 146097 * 400 + yoe) % 400 = yoe := by omega
  have here : shiftStart (12 * (days / 146097 * 400 + yoe) + month) =
      days / 146097 * 146097 + yearStart yoe + marchStart month := by
    rw [shiftStart_of _ _ months.1, dy, my]
  have next : ∀ first, first = shiftStart (12 * (days / 146097 * 400 + yoe) + month + 1) →
      days < first → endOfMonth nanos = (first - 719468) * day →
      ∃ j, shiftStart j ≤ days ∧ days < shiftStart (j + 1) ∧
        endOfMonth nanos = (shiftStart (j + 1) - 719468) * day := by
    intro first same past result
    refine ⟨12 * (days / 146097 * 400 + yoe) + month, ?_, same ▸ past, same ▸ result⟩
    rw [here]
    omega
  have value : endOfMonth nanos =
      (shiftStart (12 * (days / 146097 * 400 + yoe) + month + 1) - 719468) * day := by
    unfold endOfMonth
    simp only [hd, hyoe, hof, hmonth]
    congr 2
    by_cases last : month = 11
    · rw [ite_eq_left last]
      have : 12 * (days / 146097 * 400 + yoe) + month + 1 =
          12 * (days / 146097 * 400 + yoe + 1) + 0 := by omega
      rw [this, shiftStart_of _ 0 (by omega)]
      simp only [yearStart, marchStart]
      omega
    · rw [ite_eq_right last]
      have : 12 * (days / 146097 * 400 + yoe) + month + 1 =
          12 * (days / 146097 * 400 + yoe) + (month + 1) := by omega
      rw [this, shiftStart_of _ (month + 1) (by omega)]
      simp only [yearStart, marchStart]
      omega
  refine next _ rfl ?_ value
  by_cases last : month = 11
  · have : 12 * (days / 146097 * 400 + yoe) + month + 1 =
        12 * (days / 146097 * 400 + yoe + 1) + 0 := by omega
    rw [this, shiftStart_of _ 0 (by omega), yearEnd_next _ _ hy]
    have z : marchStart 0 = 0 := by decide
    omega
  · have : 12 * (days / 146097 * 400 + yoe) + month + 1 =
        12 * (days / 146097 * 400 + yoe) + (month + 1) := by omega
    rw [this, shiftStart_of _ (month + 1) (by omega), dy, my]
    omega

/-- For every time, `end_of_month` returns the start of the month after the one
the time falls in. -/
theorem endOfMonth_next_start (nanos : Nat) :
    ∃ k, monthStart k * day ≤ nanos ∧ nanos < monthStart (k + 1) * day ∧
      endOfMonth nanos = monthStart (k + 1) * day := by
  obtain ⟨j, lo, hi, result⟩ := endOfMonth_shift nanos
  have first : shiftStart 23638 = 719468 := by decide
  have from1970 : 23638 ≤ j := by
    refine Nat.le_of_not_lt fun early => ?_
    have upto : shiftStart (j + 1) ≤ 719468 := first ▸ shiftStart_mono (by omega)
    exact Nat.not_lt.mpr (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le hi upto)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le from1970
  have next : shiftStart (23638 + k + 1) = monthStart (k + 1) + 719468 :=
    shiftStart_monthStart (k + 1)
  rw [shiftStart_monthStart k] at lo
  rw [next] at hi result
  refine ⟨k, ?_, ?_, ?_⟩
  · have : monthStart k ≤ nanos / day := by omega
    have := Nat.mul_le_mul_right day this
    have := Nat.div_mul_le_self nanos day
    omega
  · have : nanos / day < monthStart (k + 1) := by omega
    exact (Nat.div_lt_iff_lt_mul (by unfold day second; omega : 0 < day)).mp this
  · rw [result, Nat.add_sub_cancel]

theorem monthStart_mono {a b : Nat} (h : a ≤ b) : monthStart a ≤ monthStart b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [monthStart]; omega

/-- The first day of July 2554. -/
def fitsBefore : Nat := 213483 * day

/-- Up to July 2554 the result fits a `u64`. -/
theorem endOfMonth_fits {nanos : Nat} (h : nanos < fitsBefore) :
    endOfMonth nanos ≤ 18446744073709551615 := by
  obtain ⟨k, lo, _, result⟩ := endOfMonth_next_start nanos
  have july : monthStart 7014 = 213483 := by
    have := shiftStart_monthStart 7014
    have value : shiftStart (23638 + 7014) = 213483 + 719468 := by decide
    omega
  have : monthStart (k + 1) ≤ 213483 := by
    rw [← july]
    refine monthStart_mono (Nat.le_of_not_lt fun late => ?_)
    have := monthStart_mono (a := 7014) (b := k) (by omega)
    have := Nat.mul_le_mul_right day this
    unfold fitsBefore at h
    rw [← july] at h
    omega
  rw [result]
  exact Nat.le_trans (Nat.mul_le_mul_right day this) (by decide)

/-- From July 2554 it doesn't. -/
theorem endOfMonth_overflows : 18446744073709551615 < endOfMonth fitsBefore := by decide

/-- #103: up to the multiplication that saturates, `end_of_month` neither
passes a `u64` nor subtracts below zero, for any day a `u64` time falls on
(`day_of_u64`). `days` and `first` bound the other sums, and every value is
under two million. -/
theorem endOfMonth_steps_fit (days : Nat) (from1970 : 719468 ≤ days) (last : days < 933000) :
    let era := days / 146097
    let ofEra := days % 146097
    let yoe := yearOfEra ofEra
    let ofYear := ofEra - yearStart yoe
    let month := (5 * ofYear + 2) / 153
    let year := era * 400 + yoe
    let next := if month = 11 then (year + 1, 0) else (year, month + 1)
    let first :=
      next.1 / 400 * 146097 + 365 * (next.1 % 400) + next.1 % 400 / 4 - next.1 % 400 / 100
        + (153 * next.2 + 2) / 5
    ofEra / 1460 ≤ ofEra ∧
    ofEra / 146096 ≤ ofEra - ofEra / 1460 + ofEra / 36524 ∧
    ofEra - ofEra / 1460 + ofEra / 36524 < 2000000 ∧
    yoe / 100 ≤ 365 * yoe + yoe / 4 ∧
    yearStart yoe ≤ ofEra ∧
    5 * ofYear + 2 < 2000000 ∧
    next.1 % 400 / 100 ≤ next.1 / 400 * 146097 + 365 * (next.1 % 400) + next.1 % 400 / 4 ∧
    719468 ≤ first ∧ first < 2000000 := by
  intro era ofEra yoe ofYear month year next first
  have split_days : days = era * 146097 + ofEra := by
    simp only [era, ofEra]
    omega
  have within : ofEra < 146097 := Nat.mod_lt _ (by omega)
  have spec : yoe < 400 ∧ yearStart yoe ≤ ofEra ∧ ofEra < yearEnd yoe :=
    yearOfEra_spec ofEra within
  obtain ⟨hy, lo, hi⟩ := spec
  have ofYear_is : ofYear = ofEra - yearStart yoe := rfl
  have month_is : month = (5 * ofYear + 2) / 153 := rfl
  have year_is : year = era * 400 + yoe := rfl
  have first_is : first =
      next.1 / 400 * 146097 + 365 * (next.1 % 400) + next.1 % 400 / 4 - next.1 % 400 / 100
        + (153 * next.2 + 2) / 5 := rfl
  have next_is : month = 11 ∧ next.1 = year + 1 ∧ next.2 = 0 ∨
      month ≠ 11 ∧ next.1 = year ∧ next.2 = month + 1 := by
    by_cases is : month = 11
    · have : next = (year + 1, 0) := ite_eq_left is
      exact .inl ⟨is, by rw [this], by rw [this]⟩
    · have : next = (year, month + 1) := ite_eq_right is
      exact .inr ⟨is, by rw [this], by rw [this]⟩
  clear_value ofEra yoe ofYear month year next first era
  unfold yearEnd yearStart at hi
  unfold yearStart at lo ofYear_is ⊢
  have short : ofYear < 366 := by split at hi <;> omega
  have eras : 4 ≤ era ∧ era ≤ 6 := by omega
  have past : 719468 ≤ first := by
    rcases Nat.lt_or_ge 4 era with later | four
    · omega
    have : era = 4 := by omega
    have : 369 ≤ yoe := by split at hi <;> omega
    rcases Nat.lt_or_ge 369 yoe with after | at369
    · rcases next_is with ⟨_, y, m⟩ | ⟨_, y, m⟩ <;> omega
    have : yoe = 369 := by omega
    subst yoe
    rcases next_is with ⟨_, y, m⟩ | ⟨_, y, m⟩ <;> omega
  have top : first < 2000000 := by
    rcases next_is with ⟨_, y, m⟩ | ⟨_, y, m⟩ <;> omega
  refine ⟨by omega, by omega, by omega, by omega, lo, by omega, by omega, past, top⟩

/-- The days `endOfMonth_steps_fit` asks of are those of every `u64` time. -/
theorem day_of_u64 {nanos : Nat} (h : nanos ≤ 18446744073709551615) :
    719468 ≤ nanos / day + 719468 ∧ nanos / day + 719468 < 933000 := by
  have : nanos / day ≤ 213503 := by
    have : day = 86400000000000 := by decide
    rw [this]
    omega
  exact ⟨Nat.le_add_left _ _, Nat.lt_of_le_of_lt (Nat.add_le_add_right this _) (by decide)⟩

inductive Kinds where
  | inserted
  | deleted
  | either
  deriving DecidableEq

/-- `end_of_month`, its multiplication saturating. -/
def monthEndOf (nanos : Nat) : Nat := min (endOfMonth nanos) 18446744073709551615

theorem monthEndOf_fits (nanos : Nat) : monthEndOf nanos ≤ 18446744073709551615 :=
  Nat.min_le_right _ _

theorem monthEndOf_eq {nanos : Nat} (h : nanos < fitsBefore) :
    monthEndOf nanos = endOfMonth nanos :=
  Nat.min_eq_left (endOfMonth_fits h)

/-- `leap_at` once it has the month's end. -/
def noteAt (announced : Option Kinds) (monthEnd begun : Nat) : Option (Nat × Kinds) :=
  match announced with
  | none => none
  | some kinds =>
    if monthEnd - begun ≤ day then some (monthEnd, kinds) else none

/-- `leap_at`: the month end it notes a leap at, when `announced` holds the
kinds the sync's servers announced and actual time may have been as low as
`begun` when the sync began. -/
def leapAt (announced : Option Kinds) (begun : Nat) : Option (Nat × Kinds) :=
  noteAt announced (monthEndOf begun) begun

theorem noteAt_some {announced : Option Kinds} {m begun monthEnd : Nat} {kinds : Kinds}
    (h : noteAt announced m begun = some (monthEnd, kinds)) :
    announced = some kinds ∧ monthEnd = m ∧ m - begun ≤ day := by
  cases announced with
  | none => cases h
  | some k =>
    unfold noteAt at h
    dsimp only at h
    split at h
    · rename_i noted
      cases h
      exact ⟨rfl, rfl, noted⟩
    · cases h

theorem noteAt_notes {kinds : Kinds} {m begun : Nat} (lastDay : m - day ≤ begun) :
    noteAt (some kinds) m begun = some (m, kinds) := by
  have noted : m - begun ≤ day := by omega
  exact ite_eq_left noted

/-- A leap is noted only for the end of the month `begun` is in, so never one
`begun` is already past, and only on its last day. -/
theorem leapAt_some {announced : Option Kinds} {begun monthEnd : Nat} {kinds : Kinds}
    (fits : begun < fitsBefore) (h : leapAt announced begun = some (monthEnd, kinds)) :
    announced = some kinds ∧
      (∃ k, monthStart k * day ≤ begun ∧ monthEnd = monthStart (k + 1) * day) ∧
      monthEnd - day ≤ begun ∧ begun < monthEnd := by
  obtain ⟨k, lo, hi, result⟩ := endOfMonth_next_start begun
  unfold leapAt at h
  rw [monthEndOf_eq fits] at h
  obtain ⟨said, is, lastDay⟩ := noteAt_some h
  rw [result] at is lastDay
  subst is
  exact ⟨said, ⟨k, lo, rfl⟩, by omega, hi⟩

/-- An announced leap is noted when `begun` is on the month's last day. -/
theorem leapAt_notes {kinds : Kinds} {begun : Nat} (lastDay : monthEndOf begun - day ≤ begun) :
    leapAt (some kinds) begun = some (monthEndOf begun, kinds) :=
  noteAt_notes lastDay

/- The inserted leap second at the end of 2016, announced at noon that day. -/
example : leapAt (some .inserted) (1483185600 * second) =
    some (1483228800 * second, .inserted) := by decide

/- February of 2000, a leap year, and of 2100, which isn't one. -/
example : endOfMonth (951782400 * second) = 951868800 * second := by decide
example : endOfMonth (4107456000 * second) = 4107542400 * second := by decide

end BoundedClock.Leap
