use std::time::Duration;

use super::leap::Leap;
use crate::{
    ClockError, Moment,
    wall::{self, SECOND, Sample},
};

pub(super) const UNSENT: Moment = Moment {
    wall: 0,
    monotonic: 0,
    unslewed: 0,
    uncertainty: 0,
    suspended_at_most: 0,
    suspended_at_least: 0,
};

const UNIX_EPOCH_SECONDS: i128 = 2_208_988_800;
const NANOS: i128 = SECOND as i128;
const FLOORED_STAMP_NANOS: i128 = 1;
const COARSEST_PRECISION: i8 = -6;
pub(crate) const PACKET: usize = 48;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Answer {
    pub(super) sample: Sample,
    pub(super) leap: Option<Leap>,
    pub(super) at: Moment,
}

impl Answer {
    pub(super) fn aged(self, stamped: Moment) -> Sample {
        let elapsed = stamped.unslewed.saturating_sub(self.at.unslewed);
        let moved = i128::from(stamped.wall) - i128::from(self.at.wall);
        let offset = i128::from(self.sample.offset) + i128::from(elapsed) - moved;
        Sample {
            offset: wall::clamp_i64(offset),
            bound: self
                .sample
                .bound
                .saturating_add(wall::drift(Duration::from_nanos(elapsed))),
        }
    }
}

pub(super) struct Header<'a>(&'a [u8; PACKET]);

impl<'a> Header<'a> {
    const CLIENT_V4: u8 = 0x23;
    const SERVER_MODE: u8 = 4;
    const KISS_STRATUM: u8 = 0;
    const MAX_STRATUM: u8 = 15;
    const ROOT_DELAY: usize = 4;
    const ROOT_DISPERSION: usize = 8;
    const REFERENCE_ID: usize = 12;
    const ORIGIN: usize = 24;
    const RECEIVE: usize = 32;
    const TRANSMIT: usize = 40;

    pub(super) fn request(sent: u64) -> [u8; PACKET] {
        let mut packet = [0; PACKET];
        packet[0] = Self::CLIENT_V4;
        packet[Self::TRANSMIT..].copy_from_slice(&to_ntp(sent).to_be_bytes());
        packet
    }

    pub(super) fn replying(reply: &'a [u8], sent: u64) -> Option<Self> {
        let header = Self(reply.try_into().ok()?);
        (header.mode() == Self::SERVER_MODE && header.stamp::<{ Header::ORIGIN }>() == to_ntp(sent))
            .then_some(header)
    }

    fn leap_indicator(&self) -> u8 {
        self.0[0] >> 6
    }

    fn mode(&self) -> u8 {
        self.0[0] & 0b111
    }

    fn stratum(&self) -> u8 {
        self.0[1]
    }

    fn precision(&self) -> i8 {
        i8::from_be_bytes([self.0[3]])
    }

    pub(super) fn is_kiss(&self) -> bool {
        self.stratum() == Self::KISS_STRATUM
    }

    fn is_unsynchronized(&self) -> bool {
        self.stratum() > Self::MAX_STRATUM
    }

    fn root_delay(&self) -> u32 {
        self.word::<{ Header::ROOT_DELAY }>()
    }

    fn root_dispersion(&self) -> u32 {
        self.word::<{ Header::ROOT_DISPERSION }>()
    }

    pub(super) fn reference_id(&self) -> [u8; 4] {
        self.word::<{ Header::REFERENCE_ID }>().to_be_bytes()
    }

    fn receive(&self) -> u64 {
        self.stamp::<{ Header::RECEIVE }>()
    }

    fn transmit(&self) -> u64 {
        self.stamp::<{ Header::TRANSMIT }>()
    }

    fn word<const AT: usize>(&self) -> u32 {
        const { assert!(AT + 4 <= PACKET) };
        self.0
            .get(AT..)
            .and_then(<[u8]>::first_chunk)
            .map_or(0, |word| u32::from_be_bytes(*word))
    }

    fn stamp<const AT: usize>(&self) -> u64 {
        const { assert!(AT + 8 <= PACKET) };
        self.0
            .get(AT..)
            .and_then(<[u8]>::first_chunk)
            .map_or(0, |stamp| u64::from_be_bytes(*stamp))
    }
}

pub(super) fn answer(
    reply: &[u8],
    sent: Moment,
    received: u64,
) -> Option<Result<Answer, ClockError>> {
    Some(measure(
        &Header::replying(reply, sent.wall)?,
        sent,
        received,
    ))
}

pub(super) fn authenticated(
    reply: &[u8],
    sent: Moment,
    received: u64,
) -> Result<Answer, ClockError> {
    answer(reply, sent, received).unwrap_or(Err(ClockError::Reply("it doesn't answer the request")))
}

fn measure(header: &Header, sent: Moment, received: u64) -> Result<Answer, ClockError> {
    if header.is_kiss() {
        return Err(ClockError::Kiss(header.reference_id()));
    }
    let leap = match header.leap_indicator() {
        0 => None,
        1 => Some(Leap::Insert),
        2 => Some(Leap::Delete),
        _ => return Err(ClockError::Reply("the server isn't synchronized")),
    };
    if header.is_unsynchronized() {
        return Err(ClockError::Reply("the server isn't synchronized"));
    }
    if header.precision() > COARSEST_PRECISION {
        return Err(ClockError::Reply("the server's clock is too coarse"));
    }
    let (t1, t4) = (i128::from(sent.wall), i128::from(received));
    let t2 = from_ntp(header.receive(), sent.wall);
    let t3 = from_ntp(header.transmit(), sent.wall);
    let offset = ((t2 - t1) + (t3 - t4)) / 2;
    let round_trip = ((t4 - t1) - (t3 - t2)).max(0);
    let bound = (round_trip + 1) / 2
        + root_distance(header.root_delay(), header.root_dispersion())
        + precision_nanos(header.precision())
        + FLOORED_STAMP_NANOS;
    let sample = Sample {
        offset: i64::try_from(offset).map_err(|_| ClockError::Reply("offset out of range"))?,
        bound: u64::try_from(bound).unwrap_or(u64::MAX),
    };
    Ok(Answer {
        sample,
        leap,
        at: sent,
    })
}

#[cfg(fuzzing)]
pub fn fuzz_answer(data: &[u8]) {
    let Some((sent, rest)) = data.split_first_chunk::<8>() else {
        return;
    };
    let Some((received, reply)) = rest.split_first_chunk::<8>() else {
        return;
    };
    let mut sent_at = UNSENT;
    sent_at.wall = u64::from_le_bytes(*sent);
    let received = u64::from_le_bytes(*received);
    let mut reply = reply.to_vec();
    if sent_at.wall % 2 == 1
        && let Some(origin) = reply.get_mut(Header::ORIGIN..Header::ORIGIN + 8)
    {
        origin.copy_from_slice(&to_ntp(sent_at.wall).to_be_bytes());
    }
    let _ = answer(&reply, sent_at, received);
}

fn precision_nanos(exponent: i8) -> i128 {
    let second = u128::from(SECOND);
    let nanos = match u32::try_from(exponent) {
        Ok(coarser) => second << coarser.min(64),
        Err(_) => second.div_ceil(1 << u32::from(exponent.unsigned_abs()).min(127)),
    };
    nanos as i128
}

fn root_distance(delay: u32, dispersion: u32) -> i128 {
    let shorts = u128::from(delay) + 2 * u128::from(dispersion);
    (shorts * u128::from(SECOND)).div_ceil(1 << 17) as i128
}

pub(super) fn to_ntp(nanos: u64) -> u64 {
    let nanos = i128::from(nanos);
    let seconds = (nanos / NANOS + UNIX_EPOCH_SECONDS) as u32;
    let fraction = ((nanos % NANOS) << 32) / NANOS;
    (u64::from(seconds) << 32) + fraction as u64
}

fn from_ntp(stamp: u64, near: u64) -> i128 {
    let seconds = i128::from(stamp >> 32);
    let near = i128::from(near) / NANOS + UNIX_EPOCH_SECONDS;
    let era = (near - seconds + (1 << 31)).div_euclid(1 << 32);
    let seconds = seconds + (era << 32) - UNIX_EPOCH_SECONDS;
    seconds * NANOS + ((i128::from(stamp & 0xffff_ffff) * NANOS) >> 32)
}

#[cfg(kani)]
mod verification {
    use super::*;

    // Every input is one of a few edges plus an i8: free 64-bit inputs take
    // the solver past five minutes, as does a symbolic elapsed time, through
    // the division in `drift`.
    fn near<const N: usize>(edges: [i128; N]) -> i128 {
        let at: usize = kani::any();
        kani::assume(at < N);
        edges[at] + i128::from(kani::any::<i8>())
    }

    fn fits<T: TryFrom<i128>>(value: i128) -> T {
        let value = T::try_from(value).ok();
        kani::assume(value.is_some());
        value.unwrap()
    }

    fn within_a5(unslewed: u64, actual: u64) -> bool {
        let (unslewed, actual) = (u128::from(unslewed), u128::from(actual));
        999_500 * actual <= 1_000_000 * unslewed && 1_000_000 * unslewed <= 1_000_500 * actual
    }

    fn holds(sample: Sample, offset: i128) -> bool {
        let (middle, bound) = (i128::from(sample.offset), i128::from(sample.bound));
        middle - bound <= offset && offset <= middle + bound
    }

    fn aged_holds_actual_time_under_a5(elapsed: u64) {
        let (i64_min, i64_max, u64_max) = (i64::MIN.into(), i64::MAX.into(), u64::MAX.into());
        let answer = Answer {
            sample: Sample {
                offset: fits(near([i64_min, 0, i64_max])),
                bound: fits(near([0, u64_max])),
            },
            leap: None,
            at: Moment {
                wall: fits(near([0, u64_max])),
                monotonic: 0,
                unslewed: 0,
                uncertainty: 0,
                suspended_at_most: 0,
                suspended_at_least: 0,
            },
        };
        let stamped = Moment {
            wall: fits(near([0, u64_max])),
            monotonic: 0,
            unslewed: elapsed,
            uncertainty: 0,
            suspended_at_most: 0,
            suspended_at_least: 0,
        };
        let span = 1_000_000 * i128::from(elapsed);
        let actual = fits(near([span / 1_000_500, span / 999_500]));
        kani::assume(within_a5(elapsed, actual));
        let (offset, bound) = (
            i128::from(answer.sample.offset),
            i128::from(answer.sample.bound),
        );
        let before = near([offset - bound, offset + bound]);
        kani::assume(holds(answer.sample, before));
        let after =
            before + i128::from(actual) - (i128::from(stamped.wall) - i128::from(answer.at.wall));
        kani::assume(i64_min <= after && after <= i64_max);
        let aged = answer.aged(stamped);
        assert!(holds(aged, after));
        let grown = aged.bound - answer.sample.bound;
        assert!(grown <= wall::drift(Duration::from_nanos(elapsed)));
    }

    macro_rules! aged_harnesses {
        ($($name:ident: $elapsed:expr),*) => {$(
            #[kani::proof]
            fn $name() {
                aged_holds_actual_time_under_a5($elapsed);
            }
        )*};
    }

    aged_harnesses!(
        aged_at_once: 0,
        aged_over_a_nanosecond: 1,
        aged_where_500_ppm_of_unslewed_time_misses: 3_998_000,
        aged_over_a_poll: 64_000_000_000,
        aged_over_the_whole_unslewed_range: u64::MAX
    );

    #[kani::proof]
    fn a_stamp_resolves_within_an_era_of_the_wall_clock() {
        let wall: u64 = fits(near([0, u64::MAX.into()]));
        let away = from_ntp(kani::any(), wall) - i128::from(wall);
        assert!(away.abs() <= ((1 << 31) + 1) * NANOS);
    }
}

#[cfg(test)]
mod tests {
    use proptest::{collection::vec, prelude::*};

    use super::*;
    use crate::ntp::fixtures::{NOW, TestResult, moment, reply};

    const LATER: u64 = 4_102_444_800_000_000_000;

    fn edge_or_between() -> impl Strategy<Value = f64> {
        prop_oneof![Just(-1.0), Just(1.0), -1.0f64..=1.0]
    }

    fn measured(packet: &[u8], sent: u64, received: u64) -> Option<Result<Answer, ClockError>> {
        answer(packet, moment(sent, 0, 0), received)
    }

    proptest! {
        #[test]
        fn an_aged_answer_holds_actual_time_while_drift_stays_within_a5(
            offset in -1_000_000_000_000i64..1_000_000_000_000,
            bound in 0u64..1_000_000_000,
            within in edge_or_between(),
            actual in 0u64..1_000_000_000_000,
            rate in edge_or_between(),
            moved in -1_000_000_000_000i64..1_000_000_000_000,
        ) {
            let at = moment(NOW, 1_000_000_000, 0);
            let low = (actual * 999_500).div_ceil(1_000_000);
            let high = actual * 1_000_500 / 1_000_000;
            let unslewed = low + ((high - low) as f64 * (rate + 1.0) / 2.0) as u64;
            let answer = Answer { sample: Sample { offset, bound }, leap: None, at };
            let before = i128::from(offset) + (bound as f64 * within) as i128;
            let after = before + i128::from(actual) - i128::from(moved);
            let stamped = moment(NOW.wrapping_add_signed(moved), at.unslewed + unslewed, 0);
            let aged = answer.aged(stamped);
            let (offset, bound) = (i128::from(aged.offset), i128::from(aged.bound));
            prop_assert!(offset - bound <= after && after <= offset + bound, "{after} not in {offset}±{bound}");
            prop_assert!(aged.bound - answer.sample.bound <= wall::drift(Duration::from_nanos(unslewed)));
        }

        #[test]
        fn an_exchange_bounds_every_offset_its_timestamps_allow(
            sent in NOW..LATER,
            offset in -1_000_000_000_000i64..1_000_000_000_000,
            out in 0u64..1_000_000_000,
            held in 0u64..1_000_000_000,
            back in 0u64..1_000_000_000,
        ) {
            let t2 = sent.saturating_add(out).saturating_add_signed(offset);
            let t3 = t2 + held;
            let t4 = t3.saturating_add(back).saturating_add_signed(-offset);
            prop_assume!(t4 >= sent + held);
            let (low, high) = exchange(sent, t2, t3, t4).map_err(|failed| TestCaseError::fail(failed.to_string()))?;
            let latest = i128::from(t2) - i128::from(sent);
            let earliest = i128::from(t3) - i128::from(t4);
            prop_assert!(low <= earliest && latest <= high, "{earliest}..={latest} not in {low}..={high}");
        }

        #[test]
        fn a_timestamp_round_trips_in_either_era(nanos in 0..LATER) {
            let back = from_ntp(to_ntp(nanos), nanos);
            prop_assert!((back - i128::from(nanos)).abs() <= 1);
        }

        #[test]
        fn a_timestamp_reads_back_from_up_to_68_years_away(
            nanos in NOW..LATER,
            away in -2_000_000_000i64..2_000_000_000,
        ) {
            let near = nanos.saturating_add_signed(away * 1_000_000_000);
            let back = from_ntp(to_ntp(nanos), near);
            prop_assert!((back - i128::from(nanos)).abs() <= 1);
        }

        #[test]
        fn a_bound_never_saturates(
            fields in vec(any::<u8>(), PACKET),
            sent in prop_oneof![Just(0u64), Just(u64::MAX), any::<u64>()],
            received in prop_oneof![Just(0u64), Just(u64::MAX), any::<u64>()],
            widest in any::<bool>(),
            away in (-2i32..=2, -2i32..=2),
        ) {
            let mut packet: [u8; PACKET] = fields.as_slice().try_into()?;
            packet[0] &= 0b0011_1111;
            packet[1] = 1;
            packet[3] = packet[3].cast_signed().min(COARSEST_PRECISION).cast_unsigned();
            if widest {
                packet[3] = COARSEST_PRECISION.cast_unsigned();
                packet[Header::ROOT_DELAY..Header::REFERENCE_ID].fill(u8::MAX);
            }
            let edge = (i128::from(sent) / NANOS + UNIX_EPOCH_SECONDS + (1 << 31)) as u32;
            let seconds = |away: i32| u64::from(edge.wrapping_add_signed(away)) << 32;
            packet[Header::RECEIVE..Header::TRANSMIT].copy_from_slice(&(seconds(away.0) | u64::from(u32::MAX)).to_be_bytes());
            packet[Header::TRANSMIT..].copy_from_slice(&seconds(away.1).to_be_bytes());
            if let Ok(answer) = measure(&Header(&packet), moment(sent, 0, 0), received) {
                prop_assert!(answer.sample.bound < u64::MAX);
            }
        }

        #[test]
        fn any_reply_is_parsed_or_refused_without_panicking(
            bytes in vec(any::<u8>(), 0..64),
            sent: u64,
            received: u64,
            origin_matches: bool,
        ) {
            let mut bytes = bytes;
            if origin_matches && let Some(origin) = bytes.get_mut(24..32) {
                origin.copy_from_slice(&to_ntp(sent).to_be_bytes());
            }
            let _ = measured(&bytes, sent, received);
        }
    }

    #[test]
    fn a_timestamp_round_trips_to_the_nanosecond() {
        for nanos in [NOW, NOW + 999_999_999, 0, 1] {
            let back = from_ntp(to_ntp(nanos), nanos);
            assert!((back - i128::from(nanos)).abs() <= 1, "{nanos}");
        }
    }

    #[test]
    fn a_timestamp_in_the_next_era_reads_after_2036() {
        let wrap = (1u64 << 32) - 2_208_988_800;
        let after = (wrap + 10) * 1_000_000_000;
        assert_eq!(to_ntp(after) >> 32, 10);
        assert_eq!(from_ntp(to_ntp(after), after), i128::from(after));
        let before = (wrap - 10) * 1_000_000_000;
        assert_eq!(from_ntp(to_ntp(before), after), i128::from(before));
        let later = 4_102_444_800 * 1_000_000_000;
        assert_eq!(from_ntp(to_ntp(later), later), i128::from(later));
    }

    #[test]
    fn a_unix_time_is_seconds_since_1900() {
        assert_eq!(to_ntp(0), 2_208_988_800 << 32);
        assert_eq!(to_ntp(500_000_000), (2_208_988_800 << 32) | (1 << 31));
        assert_eq!(from_ntp((2_208_988_800 << 32) | (1 << 31), 0), NANOS / 2);
    }

    #[test]
    fn the_root_distance_is_half_the_delay_and_the_dispersion_rounded_up() {
        assert_eq!(root_distance(0x0000_8000, 0x0001_0000), NANOS / 4 + NANOS);
        assert_eq!(root_distance(0, 1), 15_259);
        assert_eq!(root_distance(1, 0), 7_630);
        assert_eq!(root_distance(0, 0), 0);
        assert_eq!(precision_nanos(-6), 15_625_000);
        assert_eq!(precision_nanos(-20), 954);
        assert_eq!(precision_nanos(-30), 1);
        assert_eq!(precision_nanos(i8::MIN), 1);
        assert_eq!(precision_nanos(0), NANOS);
        assert_eq!(precision_nanos(10), 1_024 * NANOS);
        assert_eq!(precision_nanos(i8::MAX), NANOS << 64);
        assert_eq!(root_distance(u32::MAX, u32::MAX), 98_303_999_977_112);
    }

    fn exchange(t1: u64, t2: u64, t3: u64, t4: u64) -> TestResult<(i128, i128)> {
        let mut packet = reply(t1, t2, t3);
        packet[3] = i8::MIN.to_be_bytes()[0];
        packet[Header::ROOT_DELAY..Header::REFERENCE_ID].fill(0);
        let sample = measured(&packet, t1, t4).ok_or("not a reply")??.sample;
        let offset = i128::from(sample.offset);
        let bound = i128::from(sample.bound) - precision_nanos(i8::MIN);
        Ok((offset - bound, offset + bound))
    }

    #[test]
    fn an_odd_round_trip_still_bounds_the_offset_on_exact_timestamps() -> TestResult {
        let unit = 1_953_125;
        let (low, high) = exchange(
            NOW + 5 * unit,
            NOW + 10 * unit,
            NOW + 10 * unit,
            NOW + 6 * unit,
        )?;
        let (low, high) = (low + FLOORED_STAMP_NANOS, high - FLOORED_STAMP_NANOS);
        assert!(
            low <= 4 * unit as i128 && 5 * unit as i128 <= high,
            "{low}..={high}"
        );
        Ok(())
    }

    #[test]
    fn a_request_is_a_version_4_client_packet_carrying_its_send_time() {
        let packet = Header::request(NOW);
        assert_eq!(packet[0], 0x23);
        assert_eq!(packet[1..40], [0; 39]);
        assert_eq!(packet[40..48], to_ntp(NOW).to_be_bytes());
    }

    #[test]
    fn a_reply_gives_the_offset_and_the_root_distance() -> TestResult {
        let ms = 1_000_000;
        let server = 5_000 * ms;
        let packet = reply(NOW, NOW + server + 10 * ms, NOW + server + 12 * ms);
        let sample = measured(&packet, NOW, NOW + 42 * ms)
            .ok_or("not a reply")??
            .sample;
        assert!((sample.offset - 4_990 * ms as i64).abs() <= 1);
        assert_eq!(sample.bound, 20 * ms + 250 * ms + 1_000 * ms + 954 + 1);
        Ok(())
    }

    #[test]
    fn a_reply_whose_clock_ran_backwards_has_no_negative_round_trip() -> TestResult {
        let packet = reply(NOW, NOW + 50, NOW + 100);
        let sample = measured(&packet, NOW, NOW + 10)
            .ok_or("not a reply")??
            .sample;
        assert_eq!(sample.bound, 250_000_000 + 1_000_000_000 + 954 + 1);
        Ok(())
    }

    #[test]
    fn stratum_0_is_a_kiss_o_death_with_its_code() {
        let mut kiss = reply(NOW, NOW, NOW);
        kiss[0] = 0xe4;
        kiss[1] = 0;
        kiss[12..16].copy_from_slice(b"RATE");
        assert!(
            matches!(measured(&kiss, NOW, NOW), Some(Err(ClockError::Kiss(code))) if &code == b"RATE")
        );
        assert_eq!(
            ClockError::Kiss(*b"DENY").to_string(),
            "the NTP server sent Kiss-o'-Death DENY"
        );
    }

    #[test]
    fn a_reply_carries_the_leap_second_it_announces() -> TestResult {
        let leap = |indicator: u8| -> TestResult<Option<Leap>> {
            let mut packet = reply(NOW, NOW, NOW);
            packet[0] = indicator << 6 | 0x24;
            Ok(measured(&packet, NOW, NOW).ok_or("not a reply")??.leap)
        };
        assert_eq!(leap(0)?, None);
        assert_eq!(leap(1)?, Some(Leap::Insert));
        assert_eq!(leap(2)?, Some(Leap::Delete));
        Ok(())
    }

    #[test]
    fn an_answer_ages_by_the_drift_since_it_was_measured() {
        let answer = Answer {
            sample: Sample {
                offset: -3,
                bound: 7,
            },
            leap: None,
            at: moment(50_000_000_000, 1_000_000_000, 2),
        };
        assert_eq!(
            answer.aged(moment(52_000_000_000, 3_000_000_000, 3)),
            Sample {
                offset: -3,
                bound: 7 + 1_000_502,
            }
        );
        assert_eq!(
            answer.aged(moment(50_000_000_000, 1_000_000_000, 0)).bound,
            7
        );
        assert_eq!(answer.aged(moment(49_000_000_000, 0, 0)).bound, 7);
    }

    #[test]
    fn an_answer_ages_by_the_actual_time_a_slow_unslewed_clock_stands_for() {
        let answer = Answer {
            sample: Sample {
                offset: 0,
                bound: 7,
            },
            leap: None,
            at: moment(50_000_000_000, 1_000_000_000, 0),
        };
        let slow = answer.aged(moment(50_003_998_000, 1_003_998_000, 0));
        assert_eq!(slow.bound, 7 + 2_001);
    }

    #[test]
    fn an_answer_ages_on_the_unslewed_clock() {
        let answer = Answer {
            sample: Sample {
                offset: 0,
                bound: 7,
            },
            leap: None,
            at: moment(50_000_000_000, 1_000_000_000, 0),
        };
        let stamped = Moment {
            monotonic: 1_900_000_000,
            unslewed: 2_000_000_000,
            ..moment(50_900_000_000, 0, 0)
        };
        assert_eq!(
            answer.aged(stamped),
            Sample {
                offset: 100_000_000,
                bound: 7 + 500_251,
            }
        );
    }

    #[test]
    fn an_answer_moves_actual_time_with_the_unslewed_clock_across_a_step() {
        let answer = Answer {
            sample: Sample {
                offset: 10,
                bound: 7,
            },
            leap: None,
            at: moment(50_000_000_000, 1_000_000_000, 0),
        };
        let aged = answer.aged(moment(51_050_000_000, 2_000_000_000, 0));
        assert_eq!(aged.offset, 10 - 50_000_000);
        let aged = answer.aged(moment(50_950_000_000, 2_000_000_000, 0));
        assert_eq!(aged.offset, 10 + 50_000_000);
        let far = Answer {
            sample: Sample {
                offset: i64::MAX,
                bound: 0,
            },
            ..answer
        };
        assert_eq!(far.aged(moment(0, 2_000_000_000, 0)).offset, i64::MAX);
        let far = Answer {
            sample: Sample {
                offset: i64::MIN,
                bound: 0,
            },
            ..answer
        };
        assert_eq!(
            far.aged(moment(u64::MAX, 1_000_000_000, 0)).offset,
            i64::MIN
        );
    }

    #[test]
    fn a_bad_reply_is_refused() -> TestResult {
        let good = reply(NOW, NOW, NOW);
        let refused = |packet: &[u8], why: &str| {
            let measured = measured(packet, NOW, NOW);
            assert!(
                matches!(measured, Some(Err(ClockError::Reply(reason))) if reason == why),
                "{measured:?}"
            );
        };
        let mut alarm = good;
        alarm[0] = 0xe4;
        refused(&alarm, "the server isn't synchronized");
        let mut unsynced = good;
        unsynced[1] = 16;
        refused(&unsynced, "the server isn't synchronized");
        let mut stratum_15 = good;
        stratum_15[1] = 15;
        assert!(measured(&stratum_15, NOW, NOW).is_some_and(|answer| answer.is_ok()));
        let mut coarse = good;
        coarse[3] = (-5i8).to_be_bytes()[0];
        refused(&coarse, "the server's clock is too coarse");
        coarse[3] = 127;
        refused(&coarse, "the server's clock is too coarse");
        coarse[3] = (-6i8).to_be_bytes()[0];
        assert!(measured(&coarse, NOW, NOW).is_some_and(|answer| answer.is_ok()));
        let far = measured(&reply(NOW, 0, 0), NOW, u64::MAX);
        assert!(
            matches!(far, Some(Err(ClockError::Reply("offset out of range")))),
            "{far:?}"
        );
        Ok(())
    }

    #[test]
    fn an_authenticated_reply_that_doesnt_answer_the_request_is_refused() {
        let refused = |packet: &[u8]| {
            matches!(
                authenticated(packet, moment(NOW, 0, 0), NOW),
                Err(ClockError::Reply("it doesn't answer the request"))
            )
        };
        assert!(refused(&reply(NOW + 1_000, NOW, NOW)));
        assert!(refused(&reply(NOW, NOW, NOW)[..47]));
        assert!(authenticated(&reply(NOW, NOW, NOW), moment(NOW, 0, 0), NOW).is_ok());
    }

    #[test]
    fn a_datagram_that_isnt_a_reply_to_the_request_is_passed_over() {
        let good = reply(NOW, NOW, NOW);
        assert!(measured(&good[..47], NOW, NOW).is_none());
        let mut client = good;
        client[0] = 0x23;
        assert!(measured(&client, NOW, NOW).is_none());
        assert!(measured(&reply(NOW + 1_000, NOW, NOW), NOW, NOW).is_none());
        let mut kiss = reply(NOW + 1_000, NOW, NOW);
        kiss[1] = 0;
        assert!(measured(&kiss, NOW, NOW).is_none());
    }
}
