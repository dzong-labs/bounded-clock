use crate::wall::{LeapSecond, SECOND, Taken};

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
    (first - 719_468) * DAY
}

pub(super) fn leap_at(announced: &[Leap], taken: Taken) -> Option<LeapSecond> {
    let earliest = taken.earliest();
    let end = end_of_month(earliest.0);
    let on_the_last_day = end - earliest.0 <= DAY;
    let leap = LeapSecond::of_kinds(end, announced)?;
    (on_the_last_day && !leap.passed_by(earliest)).then_some(leap)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Nanos, ntp::fixtures::moment, wall::Sample};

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

    #[test]
    fn a_leap_second_is_noted_only_on_the_last_day_of_its_month() {
        let month_end = 1_798_761_600;
        let taken_at = |seconds, bound| Taken {
            sample: Sample { offset: 0, bound },
            at: moment(unix(seconds), 0, 0),
        };
        let last_day = taken_at(month_end - 3_600, 0);
        assert_eq!(leap_at(&[], last_day), None);
        let inserted = LeapSecond::of_kinds(unix(month_end), &[Leap::Insert]);
        let deleted = LeapSecond::of_kinds(unix(month_end), &[Leap::Delete]);
        assert_eq!(leap_at(&[Leap::Insert], last_day), inserted);
        assert_eq!(leap_at(&[Leap::Delete], last_day), deleted);
        let a_day_out = taken_at(month_end - 86_400, 0);
        assert_eq!(leap_at(&[Leap::Insert], a_day_out), inserted);
        let earlier = taken_at(month_end - 86_401, 0);
        assert_eq!(leap_at(&[Leap::Insert], earlier), None);
        let next_month = taken_at(month_end + 1, 0);
        assert_eq!(leap_at(&[Leap::Insert], next_month), None);
        let straddling = taken_at(month_end + 1, 2 * SECOND);
        assert_eq!(leap_at(&[Leap::Insert], straddling), inserted);
        let repeated = taken_at(month_end - 1, 0);
        assert_eq!(leap_at(&[Leap::Insert], repeated), inserted);
        assert_eq!(leap_at(&[Leap::Delete], repeated), None);
        let both = leap_at(&[Leap::Delete, Leap::Insert], last_day);
        assert_eq!(
            both.map(|leap| leap.last_second()),
            Some(Nanos(unix(month_end - 1)))
        );
        assert!(leap_at(&[Leap::Delete, Leap::Insert], repeated).is_some());
    }
}
