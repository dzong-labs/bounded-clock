use crate::wall::SECOND;

const MIN_POLL: u64 = 64 * SECOND;

const MAX_HOLD: u64 = 1_024 * SECOND;

const MAX_POLL: u64 = (1 << 17) * SECOND;

#[derive(Clone, Copy, Debug)]
pub(super) struct Schedule {
    poll: u64,
    pub(super) held_until: u64,
    pub(super) denied: bool,
    pub(super) permanent: bool,
}

impl Default for Schedule {
    fn default() -> Self {
        Self {
            poll: MIN_POLL,
            held_until: 0,
            denied: false,
            permanent: false,
        }
    }
}

impl Schedule {
    pub(super) fn asked(&mut self, now: u64) {
        if self.poll > MIN_POLL {
            self.held_until = now.saturating_add(self.poll);
        }
    }

    pub(super) fn kissed(&mut self, code: [u8; 4], now: u64, authenticated: bool) {
        match &code {
            b"RATE" => {
                let longest = if authenticated { MAX_POLL } else { MAX_HOLD };
                self.poll = self.poll.saturating_mul(2).min(longest);
                self.asked(now);
            }
            b"DENY" | b"RSTR" => {
                self.denied = true;
                self.permanent = authenticated;
                self.held_until = if authenticated {
                    u64::MAX
                } else {
                    now.saturating_add(MAX_HOLD)
                };
            }
            _ => {}
        }
    }

    pub(super) fn askable(&self, now: u64) -> bool {
        now >= self.held_until
    }

    pub(super) fn answered(&mut self, authenticated: bool) {
        self.denied = false;
        if !authenticated {
            self.poll = (self.poll / 2).max(MIN_POLL);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_rate_kiss_doubles_the_poll_and_holds_the_server() {
        let mut schedule = Schedule::default();
        assert!(schedule.askable(0));
        schedule.kissed(*b"RATE", 1_000, false);
        assert_eq!(schedule.poll, 2 * MIN_POLL);
        assert!(!schedule.askable(1_000 + 2 * MIN_POLL - 1));
        assert!(schedule.askable(1_000 + 2 * MIN_POLL));
        for _ in 0..20 {
            schedule.kissed(*b"RATE", 0, false);
        }
        assert_eq!(schedule.poll, MAX_HOLD);
        assert!(schedule.askable(MAX_HOLD));
    }

    #[test]
    fn only_a_raised_poll_holds_a_server_after_it_is_asked() {
        let mut schedule = Schedule::default();
        schedule.asked(1_000);
        assert!(schedule.askable(1_000));
        schedule.kissed(*b"RATE", 0, false);
        schedule.asked(1_000);
        assert!(!schedule.askable(1_000 + 2 * MIN_POLL - 1));
        assert!(schedule.askable(1_000 + 2 * MIN_POLL));
    }

    #[test]
    fn an_unauthenticated_answer_halves_a_raised_poll() {
        let mut schedule = Schedule::default();
        for _ in 0..3 {
            schedule.kissed(*b"RATE", 0, false);
        }
        assert_eq!(schedule.poll, 8 * MIN_POLL);
        schedule.answered(false);
        assert_eq!(schedule.poll, 4 * MIN_POLL);
        schedule.answered(true);
        assert_eq!(schedule.poll, 4 * MIN_POLL);
        for _ in 0..3 {
            schedule.answered(false);
        }
        assert_eq!(schedule.poll, MIN_POLL);
        schedule.kissed(*b"DENY", 0, false);
        schedule.answered(true);
        assert!(!schedule.denied);
    }

    #[test]
    fn an_authenticated_rate_kiss_stretches_the_poll_to_2_to_the_17_seconds() {
        let mut schedule = Schedule::default();
        for _ in 0..20 {
            schedule.kissed(*b"RATE", 0, true);
        }
        assert_eq!(schedule.poll, 131_072 * 1_000_000_000);
    }

    #[test]
    fn a_deny_or_rstr_kiss_stops_the_server_and_others_change_nothing() {
        for code in [*b"DENY", *b"RSTR"] {
            let mut schedule = Schedule::default();
            schedule.kissed(code, 1_000, false);
            assert!(schedule.denied);
            assert!(!schedule.askable(1_000 + MAX_HOLD - 1));
            assert!(schedule.askable(1_000 + MAX_HOLD));
        }
        let mut schedule = Schedule::default();
        schedule.kissed(*b"INIT", 5, false);
        assert!(schedule.askable(0));
        assert_eq!(schedule.poll, MIN_POLL);
    }
}
