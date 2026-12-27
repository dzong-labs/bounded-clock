use super::leap::Leap;
use crate::{
    ClockError,
    wall::{self, Sample},
};

pub(super) const MIN_ANSWERS: usize = 3;

pub(super) struct Vote {
    pub(super) sample: Sample,
    pub(super) truetickers: Vec<bool>,
    pub(super) leaps: Vec<Leap>,
}

pub(super) fn vote(answers: &[(Sample, Option<Leap>)]) -> Result<Vote, ClockError> {
    if answers.len() < MIN_ANSWERS {
        return Err(ClockError::TooFewAnswers {
            answered: answers.len(),
        });
    }
    let ranges: Vec<_> = answers.iter().map(|(sample, _)| range(sample)).collect();
    let (low, high) = select(&ranges).ok_or(ClockError::Disagree)?;
    let truetickers: Vec<_> = ranges
        .iter()
        .map(|&range| holds_a_majority_point(&ranges, range))
        .collect();
    let announced = answers
        .iter()
        .zip(&truetickers)
        .filter_map(|(&(_, leap), &trueticker)| leap.filter(|_| trueticker))
        .collect();
    Ok(Vote {
        sample: sample_between(low, high),
        truetickers,
        leaps: heeding_any(announced),
    })
}

fn heeding_any(mut announced: Vec<Leap>) -> Vec<Leap> {
    announced.sort();
    announced.dedup();
    announced
}

fn range(sample: &Sample) -> (i128, i128) {
    let offset = i128::from(sample.offset);
    let bound = i128::from(sample.bound);
    (offset - bound, offset + bound)
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Edge {
    Low,
    High,
}

fn majority_of(ranges: &[(i128, i128)]) -> usize {
    ranges.len() / 2 + 1
}

fn holds_a_majority_point(ranges: &[(i128, i128)], (from, to): (i128, i128)) -> bool {
    let majority = majority_of(ranges);
    let covering = |point: i128| {
        ranges
            .iter()
            .filter(|r| r.0 <= point && point <= r.1)
            .count()
    };
    ranges
        .iter()
        .map(|&(edge, _)| edge)
        .filter(|edge| (from..=to).contains(edge))
        .chain([from])
        .any(|point| covering(point) >= majority)
}

fn select(ranges: &[(i128, i128)]) -> Option<(i128, i128)> {
    let majority = majority_of(ranges);
    let mut edges: Vec<_> = ranges
        .iter()
        .flat_map(|&(low, high)| [(low, Edge::Low), (high, Edge::High)])
        .collect();
    edges.sort_unstable();
    let low = reached(edges.iter(), Edge::Low, majority)?;
    let high = reached(edges.iter().rev(), Edge::High, majority)?;
    Some((low, high))
}

fn reached<'e>(
    mut edges: impl Iterator<Item = &'e (i128, Edge)>,
    opening: Edge,
    majority: usize,
) -> Option<i128> {
    let mut covering = 0usize;
    edges
        .find(|&&(_, edge)| {
            if edge == opening {
                covering += 1;
            } else {
                covering -= 1;
            }
            covering >= majority
        })
        .map(|&(at, _)| at)
}

fn sample_between(low: i128, high: i128) -> Sample {
    let offset = wall::clamp_i64((low + high).div_euclid(2));
    let middle = i128::from(offset);
    Sample {
        offset,
        bound: u64::try_from((high - middle).max(middle - low)).unwrap_or(u64::MAX),
    }
}

#[cfg(kani)]
mod verification {
    use super::*;

    // Only the order of ends and points matters, and i8 holds every order of
    // these few; i128 values take four ranges past ten minutes.
    fn any() -> i128 {
        kani::any::<i8>().into()
    }

    fn any_ranges<const N: usize>() -> [(i128, i128); N] {
        core::array::from_fn(|_| {
            let (low, high) = (any(), any());
            kani::assume(low <= high);
            (low, high)
        })
    }

    fn covered(ranges: &[(i128, i128)], point: i128) -> bool {
        let coverage = ranges
            .iter()
            .filter(|&&(low, high)| low <= point && point <= high)
            .count();
        ranges.len() / 2 + 1 <= coverage
    }

    fn select_spans_exactly_the_points_a_majority_covers<const N: usize>() {
        let ranges = any_ranges::<N>();
        let point = any();
        if let Some((low, high)) = select(&ranges) {
            assert!(covered(&ranges, low) && covered(&ranges, high));
            assert!(!covered(&ranges, point) || (low <= point && point <= high));
        } else {
            assert!(!covered(&ranges, point));
        }
    }

    fn holds_a_majority_point_is_the_model<const N: usize>() {
        let ranges = any_ranges::<N>();
        let (from, to) = (any(), any());
        let model = ranges
            .iter()
            .map(|&(low, _)| low)
            .filter(|&low| from <= low && low <= to)
            .chain([from])
            .any(|point| covered(&ranges, point));
        assert_eq!(holds_a_majority_point(&ranges, (from, to)), model);
        let point = any();
        assert!(!(from <= point && point <= to && covered(&ranges, point)) || model);
    }

    // Leaps stay `None`: sorting and deduplicating a list of symbolic length
    // takes `heeding_any` past fifteen minutes even for three answers.
    fn any_answers<const N: usize>() -> [(Sample, Option<Leap>); N] {
        core::array::from_fn(|_| {
            let sample = Sample {
                offset: kani::any::<i8>().into(),
                bound: kani::any::<u8>().into(),
            };
            (sample, None)
        })
    }

    fn vote_is_the_model() {
        let answers = any_answers::<3>();
        let ranges = answers.map(|(sample, _)| range(&sample));
        let point = kani::any::<i16>().into();
        let voted = vote(&answers);
        match &voted {
            Err(ClockError::Disagree) => assert!(!covered(&ranges, point)),
            Ok(Vote {
                sample,
                truetickers,
                ..
            }) => {
                let (from, to) = range(sample);
                assert!(truetickers.contains(&true));
                assert!(!covered(&ranges, point) || (from <= point && point <= to));
            }
            Err(_) => unreachable!(),
        }
        // Dropping a `ClockError` unwinds the drop glue of every variant, TLS errors included.
        core::mem::forget(voted);
    }

    macro_rules! harnesses {
        ($($n:literal, $unwind:literal: $select:ident, $holds:ident;)*) => {$(
            #[kani::proof]
            #[kani::unwind($unwind)]
            fn $select() {
                select_spans_exactly_the_points_a_majority_covers::<$n>();
            }

            #[kani::proof]
            #[kani::unwind($unwind)]
            fn $holds() {
                holds_a_majority_point_is_the_model::<$n>();
            }
        )*};
    }

    harnesses! {
        1, 3: select_1, holds_1;
        2, 5: select_2, holds_2;
        3, 7: select_3, holds_3;
        4, 9: select_4, holds_4;
        5, 11: select_5, holds_5;
    }

    // `vote_too_few` in proofs/BoundedClock/Vote.lean, G14's count. A count of
    // symbolic length takes `vote` past five minutes.
    #[kani::proof]
    #[kani::unwind(4)]
    fn vote_below_three() {
        let answers = any_answers::<2>();
        for count in 0..=answers.len() {
            let voted = vote(&answers[..count]);
            assert!(
                matches!(voted, Err(ClockError::TooFewAnswers { answered }) if answered == count)
            );
            core::mem::forget(voted);
        }
    }

    #[kani::proof]
    #[kani::unwind(7)]
    fn vote_3() {
        vote_is_the_model();
    }
}

#[cfg(test)]
mod tests {
    use proptest::{collection::vec, prelude::*};

    use super::*;

    proptest! {
        #![proptest_config(crate::seeded())]

        #[test]
        fn the_selection_spans_every_point_a_majority_covers_and_no_other_edge(
            ranges in vec((-1_000i128..1_000, 0i128..500), 1..8),
        ) {
            let ranges: Vec<_> = ranges.into_iter().map(|(at, bound)| (at - bound, at + bound)).collect();
            let majority = ranges.len() / 2 + 1;
            let covering = |point: i128| ranges.iter().filter(|r| r.0 <= point && point <= r.1).count();
            let covered: Vec<i128> = ranges
                .iter()
                .flat_map(|&(low, high)| [low, high])
                .filter(|&edge| covering(edge) >= majority)
                .collect();
            let mut reversed = ranges.clone();
            reversed.reverse();
            prop_assert_eq!(select(&ranges), select(&reversed));
            match select(&ranges) {
                Some((low, high)) => {
                    prop_assert_eq!(covered.iter().min(), Some(&low));
                    prop_assert_eq!(covered.iter().max(), Some(&high));
                }
                None => prop_assert!(covered.is_empty()),
            }
        }

        #[test]
        fn the_selection_holds_a_time_most_servers_hold_whatever_the_rest_say(
            actual in -1_000i128..1_000,
            honest in vec((0i128..500, 0i128..500), 1..5),
            lying in vec((-2_000i128..2_000, 0i128..500), 0..4),
        ) {
            let lying = lying.into_iter().take(honest.len().saturating_sub(1));
            let ranges: Vec<_> = honest
                .iter()
                .map(|&(below, above)| (actual - below, actual + above))
                .chain(lying.map(|(at, bound)| (at - bound, at + bound)))
                .collect();
            let Some((low, high)) = select(&ranges) else {
                return Err(TestCaseError::fail("a majority holds the actual time"));
            };
            prop_assert!(low <= actual && actual <= high, "{ranges:?} gave {low}..={high}");
            for &honest in ranges.iter().take(honest.len()) {
                prop_assert!(holds_a_majority_point(&ranges, honest), "{honest:?} named a falseticker");
            }
        }

        #[test]
        fn a_vote_with_an_honest_majority_holds_the_actual_offset(
            actual in -1_000i64..1_000,
            // A vote needs three answers.
            (honest, lying) in (2usize..6).prop_flat_map(|honest| (
                vec((-500i64..500, 0u64..500), honest),
                vec((-2_000i64..2_000, 0u64..500), usize::from(honest == 2)..honest),
            )),
        ) {
            let answers: Vec<_> = honest
                .iter()
                .map(|&(off, extra)| Sample { offset: actual + off, bound: off.unsigned_abs() + extra })
                .chain(lying.into_iter().map(|(offset, bound)| Sample { offset, bound }))
                .map(|sample| (sample, None))
                .collect();
            let Ok(vote) = vote(&answers) else {
                return Err(TestCaseError::fail("a majority holds the actual offset"));
            };
            let (from, to) = range(&vote.sample);
            let actual = i128::from(actual);
            prop_assert!(from <= actual && actual <= to, "{answers:?} gave {from}..={to}");
            prop_assert!(vote.truetickers.iter().take(honest.len()).all(|&trueticker| trueticker));
        }

        #[test]
        fn a_vote_flags_by_majority_point_and_heeds_each_trueticker_leap_once(
            answers in vec((-50i64..50, 0u64..30, prop_oneof![
                Just(None),
                Just(Some(Leap::Insert)),
                Just(Some(Leap::Delete)),
            ]), 3..8),
        ) {
            let answers: Vec<_> = answers
                .into_iter()
                .map(|(offset, bound, leap)| (Sample { offset, bound }, leap))
                .collect();
            let ranges: Vec<_> = answers.iter().map(|(sample, _)| range(sample)).collect();
            let vote = match vote(&answers) {
                Ok(vote) => vote,
                Err(failed) => {
                    prop_assert!(matches!(failed, ClockError::Disagree), "{failed}");
                    for &range in &ranges {
                        prop_assert!(!holds_a_majority_point(&ranges, range), "{ranges:?}");
                    }
                    return Ok(());
                }
            };
            for (&range, &trueticker) in ranges.iter().zip(&vote.truetickers) {
                prop_assert_eq!(trueticker, holds_a_majority_point(&ranges, range));
            }
            prop_assert!(vote.leaps.is_sorted_by(|a, b| a < b));
            for leap in [Leap::Insert, Leap::Delete] {
                let heeded = answers
                    .iter()
                    .zip(&vote.truetickers)
                    .any(|(&(_, announced), &trueticker)| trueticker && announced == Some(leap));
                prop_assert_eq!(vote.leaps.contains(&leap), heeded);
            }
        }

        #[test]
        fn a_falseticker_holds_no_point_a_majority_covers(
            ranges in vec((-50i128..50, 0i128..30), 1..8),
            asked in (-80i128..80, 0i128..30),
        ) {
            let ranges: Vec<_> = ranges.into_iter().map(|(at, bound)| (at - bound, at + bound)).collect();
            let (from, to) = (asked.0 - asked.1, asked.0 + asked.1);
            let majority = majority_of(&ranges);
            let any_point = (from..=to)
                .any(|point| ranges.iter().filter(|r| r.0 <= point && point <= r.1).count() >= majority);
            prop_assert_eq!(holds_a_majority_point(&ranges, (from, to)), any_point);
        }

        #[test]
        fn a_sample_between_two_points_covers_them_or_is_unbounded(
            low in any::<i128>().prop_map(|at| at >> 62),
            width in any::<u64>(),
        ) {
            let high = low + i128::from(width);
            let sample = sample_between(low, high);
            let (from, to) = range(&sample);
            prop_assert!(
                sample.bound == u64::MAX || (from <= low && high <= to),
                "{low}..={high} gave {from}..={to}"
            );
        }
    }

    #[test]
    fn the_selection_spans_what_a_majority_covers() {
        let liar_overlapping = [(0, 10), (0, 10), (9, 20)];
        assert_eq!(select(&liar_overlapping), Some((0, 10)));
        assert_eq!(select(&[(0, 10), (5, 15), (12, 20)]), Some((5, 15)));
        let one_far = [(0, 10), (2, 12), (4, 14), (100, 110)];
        assert_eq!(select(&one_far), Some((4, 10)));
        assert_eq!(select(&[(0, 10), (20, 30)]), None);
        assert_eq!(select(&[(0, 10), (10, 20), (30, 40), (31, 41)]), None);
        assert_eq!(
            select(&[(0, 10), (10, 20), (10, 15), (30, 40)]),
            Some((10, 10))
        );
        assert_eq!(select(&[(3, 3)]), Some((3, 3)));
        assert_eq!(select(&[]), None);
    }

    #[test]
    fn a_range_in_the_gap_between_two_majorities_is_a_falseticker() {
        let ranges = [
            (0, 10),
            (0, 10),
            (9, 21),
            (9, 21),
            (20, 30),
            (20, 30),
            (14, 16),
        ];
        assert_eq!(select(&ranges), Some((9, 21)));
        assert!(!holds_a_majority_point(&ranges, (14, 16)));
        assert!(holds_a_majority_point(&ranges, (0, 10)));
        assert!(holds_a_majority_point(&ranges, (9, 21)));
        assert!(holds_a_majority_point(&ranges, (20, 30)));
    }

    #[test]
    fn fewer_than_three_answers_are_too_few() {
        let answer = (
            Sample {
                offset: 0,
                bound: 1,
            },
            None,
        );
        for answered in 0..MIN_ANSWERS {
            assert!(matches!(
                vote(&vec![answer; answered]),
                Err(ClockError::TooFewAnswers { answered: n }) if n == answered
            ));
        }
    }

    #[test]
    fn a_sample_between_two_points_is_their_middle_and_half_the_width() {
        let sample = |offset, bound| Sample { offset, bound };
        assert_eq!(sample_between(80, 160), sample(120, 40));
        assert_eq!(sample_between(5, 5), sample(5, 0));
        assert_eq!(sample_between(-3, 0), sample(-2, 2));
    }
}
