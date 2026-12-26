---
title: A cross-check serves the narrower of two clocks
type: decision
summary: "CrossCheckClock is its own clock over LinuxClock and NtpClock. Each reading reads both, carries a disagreement as a step of the Linux clock until chrony has measured after it, serves the narrower reading, faults only when both do, and keeps one floor over their raw readings."
status: superseded
created: 2026-12-23
---

# A cross-check serves the narrower of two clocks

Superseded by [NTP is the only clock](ntp-is-the-only-clock.md).

NTP cross-check mode in [chrony or NTP says when a step is measured](chrony-or-ntp-says-when-a-step-is-measured.md) is built as this. [The spec](https://github.com/dzong-labs/bounded-clock/blob/e8ff6de1af4c7dddd7559671d4a999f05aa51a96/docs/specs/clock.md#the-cross-checked-clock) says what the clock does.

## The decision

- A clock of its own, composed of two in named roles: a `LinuxClock` as primary and an `NtpClock` as reference.
- A disagreement is carried as a step of the Linux clock, so the one rule that releases a step, chrony's reports, ends it too.
- The carry is the distance from the system clock to the far edge of NTP's reading, plus `maxerror`, what the system clock may have slewed since `maxerror` was read, and the moment's uncertainty. chrony rewrites `maxerror` before it has measured a step, and may still be slewing out an error that offset part of the step, so the step left can be that much larger than the distance.
- The narrower reading is served, with no state of doubt.
- The clock faults only when both of its clocks do, or its own floor does, so losing one side costs the check, not the clock. `ClockStatus` shows the check is off.
- A chosen reading that ends short of the floor faults `Regressed`, even where the other clock's would not: an earlier reading was wrong, and the clock can't tell which side to trust.
- One floor over the raw readings, since a floor under each clock would carry one side's wrong `earliest` into what it compares.
- chrony unreadable or the kernel unsynchronized at construction serves NTP alone, as chrony mode's fallback does, unchecked for the life of the process: `ClockStatus.unchecked` stays `None`, and the `SystemClock` variant shows it. NTP unavailable at construction fails, since the operator asked for the check.
- NTP keeps its own schedule of 64 s, however often chrony is read.

## Alternatives

- **A feature inside `LinuxClock`.** It would give the Linux clock a server list and a sync schedule, and each clock would no longer have one job.
- **A set of clocks, combined as servers are.** Two can't outvote each other.
- **Serve NTP while a step is in doubt.** It needs a rule for when the doubt ends. The carry already ends it: while the kernel reading is widened, NTP's is the narrower.
- **Serve the kernel reading only when it lies inside NTP's.** That proves nothing about it: only an NTP reading inside the kernel's would, and NTP's is the wider of the two on a healthy host.
- **Fault on a disagreement.** A step a guest agent makes would take the clock away for as long as chrony takes to measure it.

## Why

A disagreement proves one of the two wrong without saying which. Widening the kernel reading keeps it sound if either was right, and serving NTP's takes NTP's word, on the premise that the kernel side is the one that can be silently wrong: a step chrony hasn't measured leaves no sign in `maxerror`. A wrong NTP reading, from a majority of lying servers or a broken drift bound, is therefore served even where the kernel was right.

The cost is that readings rest on both clocks' assumptions, not on either alone, and that a step which still overlaps NTP is unseen ([E50](https://github.com/dzong-labs/bounded-clock/blob/e8ff6de1af4c7dddd7559671d4a999f05aa51a96/docs/assume-guarantee.md)).
