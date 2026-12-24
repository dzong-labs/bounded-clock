---
title: A floor keeps earliest from stepping back
type: decision
summary: "Each clock raises a reading's earliest to the highest it has given, under its own lock, faults Regressed when a reading ends short of it, stays faulted until the reading's own earliest catches up, and resets it only across an inserted leap."
status: evolving
created: 2026-12-23
---

# A floor keeps earliest from stepping back

G7 in [assume-guarantee](../assume-guarantee.md) promises that a later reading of one clock never has a lower `earliest`, and G8, that a moment waited out stays passed, follows from it. A raw reading keeps neither: on a healthy Linux host the kernel adds 500 µs to `maxerror` once a second ([#65](https://github.com/dzong-labs/bounded-clock/issues/65)). [The floor](../specs/clock.md#the-floor) says what the clock does.

## The decision

- The floor is a field under the lock each clock already reads under, one for each clock. A clock that reads over two others applies one floor of its own to their raw readings, as [`CrossCheckClock`](a-cross-check-serves-the-narrower-of-two-clocks.md) does.
- The raw reading's clocks are read under that lock.
- A reading that ends short of the floor faults `Regressed`, a variant of its own, so an operator can tell an earlier wrong reading from a clock that is unsynchronized or drifting.
- The fault latches until a raw `earliest` reaches the floor.
- Only a sync that clears a leap and agrees with the window moved back a second resets it.

## Alternatives

- **An atomic raised with `fetch_max`.** Both clocks already lock, and a reset would race with a reading computed from the old window. `earliest` rises on nearly every reading, so loading before writing saves nothing.
- **A floor shared by the clocks a process holds.** One clock's wrong reading would fault the others.
- **Serve again once `latest` reaches the floor.** The floor can still be past actual time then.
- **Drop the floor on a fault.** `earliest` would step back, which is what it is for.
- **Reset on any window restart.** After a disagreement either the old samples or the new one may be wrong.

## Why

A fault is the clock's answer when it can't bound actual time, and two of its own readings that can't both be right are such a case. The cost is that a wrong `earliest` is given again until actual time passes it, so G2 rests on the assumptions having held since the clock was built or last reset, and that a large error faults the clock for as long as its size, or until a restart.
