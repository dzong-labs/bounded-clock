---
title: A floor keeps earliest from stepping back
type: decision
summary: "NtpClock raises a reading's earliest to the highest it has given, one floor per instance, under its lock, faults Regressed when a reading ends short of it, stays faulted until the reading's own earliest catches up, and never resets it."
status: evolving
created: 2026-12-23
---

# A floor keeps earliest from stepping back

G7 in [assume-guarantee](../assume-guarantee.md) promises that a later reading of one clock never has a lower `earliest`, and G8, that a moment waited out stays passed, follows from it. A raw reading keeps neither: a step of the system clock either way widens a reading, and a window drops its narrowest sample or raises its drift allowance ([#65](https://github.com/dzong-labs/bounded-clock/issues/65)). [The floor](../specs/clock.md#the-floor) says what the clock does.

## The decision

- The floor is a field under the lock `NtpClock` already reads under, one for each instance.
- The raw reading's clocks are read under that lock.
- A reading that ends short of the floor faults `Regressed`, a variant of its own, so an operator can tell an earlier wrong reading from a clock that is unsynchronized or drifting.
- The fault latches until a raw `earliest` reaches the floor.
- Nothing resets it, a leap second included: the clock faults from before the repeated second until a sync certain to have begun after it, so the floor isn't ahead of actual time.

## Alternatives

- **An atomic raised with `fetch_max`.** The clock already locks, and a reset would race with a reading computed from the old window. `earliest` rises on nearly every reading, so loading before writing saves nothing.
- **A floor shared by the `NtpClock`s a process holds.** One instance's wrong reading would fault the others.
- **Serve again once `latest` reaches the floor.** The floor can still be past actual time then.
- **Drop the floor on a fault.** `earliest` would step back, which is what it is for.
- **Reset on any window restart.** After a disagreement either the old samples or the new one may be wrong.
- **Reset at an inserted leap.** Needed only while a sync spanning the leap could clear it ([#102](https://github.com/dzong-labs/bounded-clock/issues/102)).

## Why

A fault is the clock's answer when it can't bound actual time, and two of its own readings that can't both be right are such a case. The cost is that a wrong `earliest` is given again until actual time passes it, so G2 rests on the assumptions having held since the clock was built, and that a large error faults the clock for as long as its size, or until a restart.
