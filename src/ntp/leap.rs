use std::time::Duration;

use super::packet::Answer;
use crate::{
    Moment, Nanos, Reading,
    wall::{self, LeapSecond, SECOND, Sample, Taken},
};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Leap {
    Insert,
    Delete,
}

const DAY: u64 = 86_400 * SECOND;

// Howard Hinnant's civil_from_days and days_from_civil.
fn end_of_month(nanos: u64) -> u64 {
    let days = nanos / DAY + 719_468;
    let era = days / 146_097;
    let of_era = days % 146_097;
    let year_of_era = (of_era - of_era / 1_460 + of_era / 36_524 - of_era / 146_096) / 365;
    let of_year = of_era - (365 * year_of_era + year_of_era / 4 - year_of_era / 100);
    let month = (5 * of_year + 2) / 153;
    let year = era * 400 + year_of_era;
    let (year, month) = if month == 11 {
        (year + 1, 0)
    } else {
        (year, month + 1)
    };
    let (era, year_of_era) = (year / 400, year % 400);
    let first = era * 146_097 + 365 * year_of_era + year_of_era / 4 - year_of_era / 100
        + (153 * month + 2) / 5;
    (first - 719_468).saturating_mul(DAY)
}

pub(super) fn leap_at(announced: &[Leap], begun: Nanos) -> Option<LeapSecond> {
    let end = end_of_month(begun.0);
    LeapSecond::of_kinds(end, announced).filter(|_| end - begun.0 <= DAY)
}

// A minority of the answers may be false, so the median of their ends is no
// further out than some honest answer's.
fn median(mut ends: Vec<Nanos>) -> Nanos {
    ends.sort_unstable();
    let middle = ends.len().saturating_sub(1) / 2;
    ends.get(middle).copied().unwrap_or_default()
}

// The replies' aged ends would carry a leap between as if there were none. A
// lower end is late by any actual time the unslewed clock didn't count: its
// drift, and a pause, which the jump check lets through only within what it
// widens by (the widest, as requests can share an unslewed reading with
// a pause between them). The second is margin beyond both.
pub(super) fn spanned(answers: &[(Answer, Sample)], stamped: Moment) -> Reading {
    let first = answers.iter().map(|(answer, _)| answer.at.unslewed).min();
    let since = stamped
        .unslewed
        .saturating_sub(first.unwrap_or(stamped.unslewed));
    let widened = answers
        .iter()
        .map(|(answer, _)| wall::widening(answer.at, stamped).unwrap_or(u64::MAX))
        .max()
        .unwrap_or_default();
    let uncounted = wall::drift(Duration::from_nanos(since)).saturating_add(widened);
    let sent = answers.iter().map(|&(answer, _)| {
        let at = answer.at;
        Taken {
            sample: answer.sample,
            at,
        }
        .earliest()
    });
    let stored = answers.iter().map(|&(_, sample)| {
        Taken {
            sample,
            at: stamped,
        }
        .latest()
    });
    let earliest = median(sent.collect());
    Reading {
        earliest: Nanos(
            earliest
                .0
                .saturating_sub(since)
                .saturating_sub(uncounted)
                .saturating_sub(SECOND),
        ),
        latest: median(stored.collect()),
    }
}

#[cfg(kani)]
mod verification {
    use super::*;
    use crate::wall::MAX_DRIFT_PPB;
    use crate::wall::verification::{U64_MAX, fits, near, widening};

    // `endOfMonth` in proofs/BoundedClock/Leap.lean, which is proved to be the
    // calendar's next month.
    fn model(nanos: i128) -> i128 {
        let day = i128::from(DAY);
        let days = nanos / day + 719_468;
        let of_era = days % 146_097;
        let yoe = (of_era - of_era / 1_460 + of_era / 36_524 - of_era / 146_096) / 365;
        let of_year = of_era - (365 * yoe + yoe / 4 - yoe / 100);
        let month = (5 * of_year + 2) / 153;
        let year = days / 146_097 * 400 + yoe;
        let (year, month) = if month == 11 {
            (year + 1, 0)
        } else {
            (year, month + 1)
        };
        let first = year / 400 * 146_097 + 365 * (year % 400) + year % 400 / 4 - year % 400 / 100
            + (153 * month + 2) / 5;
        ((first - 719_468) * day).min(u64::MAX.into())
    }

    fn edge() -> u64 {
        let day = i128::from(DAY);
        let nanos = near([
            0,
            11_016 * day,
            11_017 * day,
            11_323 * day,
            19_783 * day,
            20_089 * day,
            47_541 * day,
            47_847 * day,
            213_483 * day - 128,
        ]);
        kani::assume((0..213_483 * day).contains(&nanos));
        fits(nanos)
    }

    #[kani::proof]
    #[kani::solver(kissat)]
    fn end_of_month_matches_the_model() {
        let nanos = edge();
        assert_eq!(i128::from(end_of_month(nanos)), model(nanos.into()));
    }

    // `spannedBegun` in proofs/BoundedClock/Across.lean, over `unseen` in
    // History.lean.
    #[kani::proof]
    #[kani::unwind(4)]
    #[kani::solver(kissat)]
    fn spanned_matches_the_model() {
        let edges = [0, 2 * i128::from(SECOND), U64_MAX];
        let at = |_| Moment {
            wall: fits(near(edges)),
            monotonic: 0,
            unslewed: fits(near(edges)),
            uncertainty: fits(near(edges)),
            suspended_at_most: 0,
            suspended_at_least: 0,
        };
        let sample = |_| Sample {
            offset: kani::any::<i8>().into(),
            bound: kani::any::<u8>().into(),
        };
        let answers: [(Answer, Sample); 3] = std::array::from_fn(|n| {
            let answer = Answer {
                sample: sample(n),
                leap: None,
                at: at(n),
            };
            (answer, sample(n))
        });
        let stamped = at(3);
        let clamp = |nanos: i128| nanos.clamp(0, U64_MAX);
        let end = |wall: u64, sample: Sample, side: i128| {
            let middle = clamp(i128::from(wall) + i128::from(sample.offset));
            clamp(middle + side * i128::from(sample.bound))
        };
        let middle = |[a, b, c]: [i128; 3]| a.min(b).max(a.max(b).min(c));
        let sent = middle(answers.map(|(answer, _)| end(answer.at.wall, answer.sample, -1)));
        let stored = middle(answers.map(|(_, aged)| end(stamped.wall, aged, 1)));
        let first = answers.map(|(answer, _)| answer.at.unslewed);
        let first = first[0].min(first[1]).min(first[2]);
        let since = (i128::from(stamped.unslewed) - i128::from(first)).max(0);
        let drift =
            ((since * i128::from(MAX_DRIFT_PPB) + 999_999_999) / 1_000_000_000).min(U64_MAX);
        let widened = answers
            .map(|(answer, _)| widening(answer.at, stamped).unwrap_or(U64_MAX))
            .into_iter()
            .fold(0, i128::max);
        let reading = spanned(&answers, stamped);
        assert_eq!(
            i128::from(reading.earliest.0),
            clamp(sent - since - clamp(drift + widened) - i128::from(SECOND))
        );
        assert_eq!(i128::from(reading.latest.0), stored);
    }

    #[kani::proof]
    #[kani::unwind(4)]
    #[kani::solver(kissat)]
    fn leap_at_matches_the_model() {
        let month_end: i128 = 20_089 * i128::from(DAY);
        let second = i128::from(SECOND);
        let begun: u64 = fits(near([
            month_end - i128::from(DAY),
            month_end - second,
            month_end,
        ]));
        let announced: &[Leap] = match kani::any::<u8>() % 4 {
            0 => &[],
            1 => &[Leap::Insert],
            2 => &[Leap::Delete],
            _ => &[Leap::Insert, Leap::Delete],
        };
        let end: u64 = fits(model(begun.into()));
        let expected = LeapSecond::of_kinds(end, announced).filter(|_| end - begun <= DAY);
        assert_eq!(leap_at(announced, Nanos(begun)), expected);
    }

    // A length of its own for each case, since the solver unwinds the sort of a
    // symbolic one without end.
    fn median_within<const N: usize>() {
        let ends: [u8; N] = kani::any();
        let honest: [bool; N] = kani::any();
        kani::assume(2 * honest.iter().filter(|&&honest| honest).count() > N);
        let at = |end: u8| Nanos(end.into());
        let middle = median(ends.map(at).to_vec());
        let marked = ends.iter().zip(honest);
        assert!(
            marked
                .clone()
                .any(|(&end, honest)| honest && middle <= at(end))
        );
        assert!(
            marked
                .clone()
                .any(|(&end, honest)| honest && at(end) <= middle)
        );
    }

    #[kani::proof]
    #[kani::unwind(6)]
    fn median_is_within_an_honest_majority_of_up_to_three() {
        median_within::<1>();
        median_within::<2>();
        median_within::<3>();
    }

    #[kani::proof]
    #[kani::unwind(7)]
    fn median_is_within_an_honest_majority_of_four_or_five() {
        median_within::<4>();
        median_within::<5>();
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;
    use crate::{
        Nanos,
        ntp::fixtures::{MONTH_END, TestResult, moment},
        wall::Sample,
    };

    fn unix(seconds: u64) -> u64 {
        seconds * 1_000_000_000
    }

    #[test]
    fn a_leap_second_falls_at_the_end_of_the_month() {
        assert_eq!(end_of_month(unix(1_797_336_000)), unix(1_798_761_600));
        assert_eq!(end_of_month(unix(1_782_863_999)), unix(1_782_864_000));
        assert_eq!(end_of_month(unix(1_782_864_000)), unix(1_785_542_400));
        assert_eq!(end_of_month(unix(1_835_395_200)), unix(1_835_481_600));
        assert_eq!(end_of_month(unix(1_772_240_400)), unix(1_772_323_200));
        assert_eq!(end_of_month(0), unix(2_678_400));
        assert_eq!(end_of_month(unix(4_107_478_800)), unix(4_107_542_400));
        assert_eq!(end_of_month(unix(951_804_000)), unix(951_868_800));
        assert_eq!(end_of_month(unix(4_102_444_799)), unix(4_102_444_800));
        assert_eq!(end_of_month(unix(1_799_971_200)), unix(1_801_440_000));
        assert_eq!(end_of_month(unix(4_108_752_000)), unix(4_110_220_800));
        assert_eq!(end_of_month(unix(4_133_937_600)), unix(4_133_980_800));
        assert_eq!(end_of_month(unix(4_107_585_600)), unix(4_110_220_800));
        assert_eq!(end_of_month(unix(13_574_606_400)), unix(13_574_649_600));
    }

    fn noted(announced: &[Leap], taken: Taken) -> Option<LeapSecond> {
        leap_at(announced, taken.earliest())
    }

    #[test]
    fn a_leap_second_is_noted_only_on_the_last_day_of_its_month() {
        let month_end = MONTH_END / SECOND;
        let taken_at = |seconds, bound| Taken {
            sample: Sample { offset: 0, bound },
            at: moment(unix(seconds), 0, 0),
        };
        let last_day = taken_at(month_end - 3_600, 0);
        assert_eq!(noted(&[], last_day), None);
        let inserted = LeapSecond::of_kinds(unix(month_end), &[Leap::Insert]);
        let deleted = LeapSecond::of_kinds(unix(month_end), &[Leap::Delete]);
        assert_eq!(noted(&[Leap::Insert], last_day), inserted);
        assert_eq!(noted(&[Leap::Delete], last_day), deleted);
        let a_day_out = taken_at(month_end - 86_400, 0);
        assert_eq!(noted(&[Leap::Insert], a_day_out), inserted);
        let earlier = taken_at(month_end - 86_401, 0);
        assert_eq!(noted(&[Leap::Insert], earlier), None);
        let next_month = taken_at(month_end + 1, 0);
        assert_eq!(noted(&[Leap::Insert], next_month), None);
        let straddling = taken_at(month_end + 1, 2 * SECOND);
        assert_eq!(noted(&[Leap::Insert], straddling), inserted);
        let repeated = taken_at(month_end - 1, 0);
        assert_eq!(noted(&[Leap::Insert], repeated), inserted);
        assert_eq!(noted(&[Leap::Delete], repeated), deleted);
        let both = noted(&[Leap::Delete, Leap::Insert], last_day);
        assert_eq!(
            both.map(|leap| leap.last_second()),
            Some(Nanos(unix(month_end - 1)))
        );
        assert!(noted(&[Leap::Delete, Leap::Insert], repeated).is_some());
    }

    // The slow read of the stored moment is what lets the pause through the jump
    // check.
    // With the stored moment's system clock read as early as its uncertainty
    // allows, the pause is twice what the clocks show.
    #[test]
    fn a_pause_a_slow_clock_read_lets_through_doesnt_date_a_sync_late() -> TestResult {
        let sent = moment(MONTH_END - SECOND / 2, 0, 0);
        let stored = moment(MONTH_END + 3 * SECOND / 2, 0, 2 * SECOND);
        for pause in [2, 4] {
            let answer = Answer {
                sample: Sample {
                    offset: pause * SECOND.cast_signed(),
                    bound: 0,
                },
                leap: None,
                at: sent,
            };
            let answers = vec![(answer, answer.aged(stored)?); 3];
            assert!(answers.iter().all(|(_, aged)| aged.bound > SECOND));
            assert!(spanned(&answers, stored).earliest <= Nanos(sent.wall));
        }
        Ok(())
    }

    #[test]
    fn a_sync_may_have_begun_earlier_by_what_the_unslewed_clock_may_miss() -> TestResult {
        let sent = moment(MONTH_END, 0, 0);
        let stored = moment(MONTH_END + 1_000 * SECOND, 1_000 * SECOND, 0);
        let answer = Answer {
            sample: Sample {
                offset: 0,
                bound: 0,
            },
            leap: None,
            at: sent,
        };
        let answers = vec![(answer, answer.aged(stored)?); 3];
        let drift = wall::drift(Duration::from_secs(1_000));
        let earliest = MONTH_END - 1_000 * SECOND - drift - SECOND;
        assert_eq!(spanned(&answers, stored).earliest, Nanos(earliest));
        Ok(())
    }

    #[test]
    fn the_median_leaves_a_minority_outside_it_either_way() {
        let median = |ends: &[u64]| median(ends.iter().map(|&end| Nanos(end)).collect());
        for ends in [[0, 1, 5, 6, 7], [5, 6, 7, 8, 9], [9, 7, 1, 6, 5]] {
            assert!((Nanos(5)..=Nanos(7)).contains(&median(&ends)), "{ends:?}");
        }
        assert_eq!(median(&[3, 1, 2]), Nanos(2));
        assert_eq!(median(&[]), Nanos(0));
    }

    #[test]
    fn a_time_in_the_last_month_of_the_range_notes_no_leap() {
        assert_eq!(leap_at(&[], Nanos(u64::MAX)), None);
        let at_the_end = LeapSecond::of_kinds(u64::MAX, &[Leap::Insert]);
        assert_eq!(leap_at(&[Leap::Insert], Nanos(u64::MAX)), at_the_end);
        for nanos in [FITS_BEFORE * DAY, u64::MAX] {
            assert_eq!(end_of_month(nanos), u64::MAX);
        }
    }

    // The calendar `monthStart` in proofs/BoundedClock/Leap.lean: the first day
    // of each month from January 1970.
    fn month_starts() -> impl Iterator<Item = u64> {
        (1970..)
            .flat_map(|year: u64| {
                let leap = year.is_multiple_of(4)
                    && (!year.is_multiple_of(100) || year.is_multiple_of(400));
                let february = if leap { 29 } else { 28 };
                [31, february, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
            })
            .scan(0, |start, length| {
                let this = *start;
                *start += length;
                Some(this)
            })
    }

    // The first day of July 2554, from when the next month's start no longer
    // fits.
    const FITS_BEFORE: u64 = 213_483;

    #[test]
    fn every_day_that_fits_ends_its_month_where_the_calendar_does() {
        let starts: Vec<_> = month_starts()
            .take_while(|&start| start <= FITS_BEFORE)
            .collect();
        assert_eq!(starts.last(), Some(&FITS_BEFORE));
        for month in starts.windows(2) {
            let &[start, next] = month else { continue };
            for day in start..next {
                for nanos in [day * DAY, day * DAY + DAY - 1] {
                    assert_eq!(end_of_month(nanos), next * DAY, "{nanos}");
                }
            }
        }
    }

    proptest! {
        #![proptest_config(crate::seeded())]

        #[test]
        fn a_leap_is_noted_as_the_model_does(
            day in 0..FITS_BEFORE,
            into in prop_oneof![0..DAY, DAY - 2 * SECOND..DAY],
            kinds in proptest::sample::subsequence(vec![Leap::Insert, Leap::Delete], 0..=2),
        ) {
            let earliest = day * DAY + into;
            let end = end_of_month(earliest);
            let expected = LeapSecond::of_kinds(end, &kinds).filter(|_| end - earliest <= DAY);
            prop_assert_eq!(leap_at(&kinds, Nanos(earliest)), expected);
        }
    }
}
