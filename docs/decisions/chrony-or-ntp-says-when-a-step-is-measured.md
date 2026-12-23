---
title: chrony or NTP says when a step is measured
type: decision
summary: "LinuxClock stops taking drops of the kernel's bound as a sign that chrony has measured a step. The operator configures chrony mode, which reads chrony's tracking, sources and sourcestats reports over its command port on localhost, or NTP cross-check mode, which checks the kernel against the clock's own NTP sync."
status: evolving
created: 2026-12-22
---

# chrony or NTP says when a step is measured

`LinuxClock` widens each reading by the steps the kernel's bound doesn't cover, the carry. The carry holds a step until a source outside the kernel shows that the step has been measured: chrony, through its reports, or the clock's own NTP sync. The operator chooses which in configuration; the library doesn't choose at runtime. This is the design for [#59](https://github.com/dzong-labs/bounded-clock/issues/59). Chrony mode is built; NTP cross-check mode isn't yet.

## The problem

[The Linux clock](../specs/clock.md#the-linux-clock) reads the kernel's `maxerror`, which chrony keeps. When something other than chrony steps the system clock, such as `date -s`, a hypervisor's guest agent or `ntpdate`, the kernel clears its NTP state: it sets `STA_UNSYNC`, and `maxerror` to 16 s. chrony doesn't detect a step under 10 s. Its next write to the kernel restores its cached status, synchronized, with its old `maxerror`. From then on it rewrites `maxerror` from its own estimate on every synced packet, before it has measured the step. The kernel's bound therefore gives no sign that chrony has measured a step.

The carry used to start decaying at the second drop of the kernel's bound, on the premise that by then chrony has measured the step. Both drops can come before any measurement, so the carry is gone within about 12 times the step while the clock is still off by about the step, and readings miss actual time without a fault. A process that starts in that window trusts the stale bound with no carry at all.

## The decision

The operator configures one of two modes.

**chrony mode** needs no network. `LinuxClock` reads chrony's `tracking`, `sources` and `sourcestats` reports over chrony's command port, UDP 323 on localhost. `tracking`'s `Last offset`, `RMS offset` and `Update interval` change at each reference update, and only then. `sources` gives each source's state, reachability and the age of its latest sample, and `sourcestats` the span of each one's regression. The carry holds a step until every sample of every source chrony could combine, reachable or deemed selectable, postdates the step, and chrony has made a reference update since that rests only on sources checked, at reads a second apart, in place of the rule of two drops. Releasing a carry needs the refresher, or a caller that refreshes as `refresh_interval` says. The project takes on the dependency on chrony's command protocol and maintains its own client for it.

**NTP cross-check mode** needs the operator to open the network to NTP servers and configure them. `SystemClock` keeps its own `NtpClock` sync, for example from the refresher, and checks the kernel's readings against it. A disagreement counts as a step. While a step is in doubt, `SystemClock` serves the `NtpClock`'s readings. The cross-check doesn't depend on having seen the step, so it also covers a process started after a step that nothing has measured. The network access and the server configuration are the operator's cost.

**When chrony can't be reached at construction**, the clock fails fast. `SystemClock::detect(Mode::Chrony { fallback })` and `LinuxClock::detect` return `ClockError::Chrony` rather than a clock. Where `fallback` names servers, `SystemClock` falls to NTP instead. Otherwise the error says the clock can't continue. It is fatal, not transient, and a caller must not retry it as it would a fault. The library never panics.

**When chrony becomes unreachable after construction**, as while chrony restarts, no reading faults. The kernel's bound stays sound while it grows by 500 ppm, and a carried step stays whole while chrony can't say it has measured it, so readings stay sound, only wider. `refresh` returns the error, and `ClockStatus` reports how long chrony has been unreachable and the step carried, for the operator to alert on. `fallback` applies only at construction: a `SystemClock` on the Linux clock doesn't hold an `NtpClock` to fall to later.

**Known limitation.** In chrony mode alone, a process that starts after a step chrony hasn't yet measured can't know the step happened. The kernel's bound and chrony's report both look as they would with no step, and the process has no earlier reading to compare with. Its readings can miss actual time by up to the step, without a fault, until chrony measures it. This is stated as a known limitation of the assumption taken of chrony, as E39 is of A6 in [assume-guarantee](../assume-guarantee.md). NTP cross-check mode doesn't have it.

chrony restores a synchronized status over the kernel flag a step cleared, without having measured the step. Reporting that upstream is open and separate from this decision. The fix doesn't wait on it.

## Alternatives

- **Keep the rule of two drops.** It rests on a sign chrony doesn't give, as #59 shows.
- **Never decay the carry.** Holding every step for the life of the process is sound, but each step widens every later reading. The carry only grows, and once it and the kernel's bound pass 1 s, the clock faults `Unsynchronized` until the process restarts.
- **Fault after any step until restart.** Sound, but steps from a hypervisor or guest agent are routine, so a service would lose its clock until someone restarts it.
- **Start from scratch after a step.** Rebuilding the clock, as a restart does, drops the carry, and the fresh clock trusts the same stale `maxerror` that caused the miss. It enters the known limitation above on purpose.
- **One mode, chosen by the library at runtime.** Opening the network is a decision about the host's exposure, which belongs to the operator. A library that reached for NTP servers whenever chrony was missing would make that decision for them.

## Why

Each mode takes the evidence that a step has been measured from a source that has it. chrony knows when it last measured; the kernel's bound doesn't say. The clock's own NTP sync measures the offset directly, so it needs no account of the step at all.

chrony mode costs the project a dependency on chrony's command interface and a read of chrony's state on the Linux path. It also binds `LinuxClock` to chrony: a host kept by another time service, such as ntpd or systemd-timesyncd, has no chrony socket, so it takes NTP or fails at construction. In return it fixes #59 with no network access, and replaces the carry's guess with chrony's own record.

NTP cross-check mode costs the operator outbound NTP and NTS, a server list, and the wider readings NTP gives while a step is in doubt. In return it detects steps the process never saw, which chrony mode can't.

Leaving the choice to configuration keeps the host's exposure the operator's decision, and keeps each cost with the party that chose it.

## Settled in the implementation

1. **How the mode is configured.** The constructor takes it: `SystemClock::detect(Mode::Chrony { fallback: Option<Servers> })`. There is no default. `Mode` is non-exhaustive, so `Mode::CrossCheck(Servers)` can join it when NTP cross-check mode is built.
2. **What "measured after the step" means.** A `Ref time` later than the step isn't enough. `combine_sources` averages in sources that haven't sampled since the step, which report about no offset, and each source's regression keeps samples from before the step until its runs test prunes them, at least three samples a source. With four sources of equal weight and only the selected one resampled, chrony can measure an offset of 0 while the clock is still off by three quarters of the step. So the carry is held until chrony selects a source and every source it could combine has its oldest sample after the step: `since_sample` plus `span_seconds` short of the step's age on the monotonic clock by more than 2 s and the step carried, rounded up to a second. Both are whole seconds, and chrony dates a sample taken before a step back by the stepped clock, so it looks younger by the step. Comparing ages on the monotonic clock avoids comparing `Ref time`, a UTC time by chrony's estimate, across the step. That read notes `tracking`'s `Last offset`, `RMS offset` and `Update interval`, which chrony sets only at a reference update, and the sources checked. `Ref time` can't mark an update: chrony adds up to a second of random error to it at each update, and its parameter-change handler moves it at any change of frequency or offset, such as `tempcomp`'s, without a measurement. The carry is released at once at a later read whose three fields have changed, whose sources pass the same test and were all among those checked. A new step restarts the watch.

   The sources to check aren't only those chrony marks combined. chrony reselects without a reference update, after a sample of a source it doesn't select and when a source turns unreachable, so its marks show its latest selection, not what its latest update combined: a source with samples from before the step can be combined at an update and marked out before the next read. chrony may also combine a source it can't reach while it deems it selectable. So a read checks every source that is reachable or that chrony marks selected, combined or selectable, and the reads of a watch end within 2 s of the start of the one before. A source combined at an update was reachable or selectable then, and turns unreachable only after eight polls without an answer, so a read within 2 s checks it unless it is polled eight times in 2 s, at `minpoll` −3 or lower. While a step is carried and chrony answers, `refresh_interval` is a second and the refresher reads that often; a read that fails or comes later starts the watch again. This keeps the release off `now()`'s path, in `refresh`, which is why releasing needs the refresher running, or a caller refreshing as `refresh_interval` says.
3. **Which socket, and its permissions.** UDP port 323 at `127.0.0.1` and `[::1]`. chrony answers localhost whatever `cmdallow` says, and lets it run only the open commands, which `opencommands` configures from chrony 4.7 and which include `tracking`, `sources` and `sourcestats` by default. The Unix domain socket gives full access, but its directory is open only to root and the chrony group, with nothing to gain for reports. A container in its own network namespace reaches neither.
4. **What protocol, and its cost per read.** The client speaks version 6 of chrony's binary command protocol, whose four reports have kept one layout since chrony 3.0, written from the layouts rather than from chrony's code. Any refusal, version mismatch, malformed or short reply, or timeout of 100 ms counts as chrony unreachable, never as data. chrony is read at construction and from `refresh`, which reads `tracking` alone, or while a step is carried, `tracking` and two requests a source. `now()` never asks chrony. `chronyc -c tracking` was passed over: it needs the binary installed, spawns a process a read, and reads the same port as any other user.
5. **The kernel's synchronized flag.** Chrony mode still requires it, so without `rtcsync`, where chrony never clears `STA_UNSYNC` on Linux, `SystemClock` takes NTP where `fallback` allows and otherwise fails `Unsynchronized` at construction. [The Linux clock](../specs/clock.md#the-linux-clock) says so.
6. **What the spec says of chrony's polls.** The two-poll bound went with the rule of two drops. A carry now lasts until each source chrony could combine has sampled at least three times since the step.
7. **Steps chrony makes itself.** The clock can't tell a step chrony makes, as `makestep` does, from another's, and carries it. chrony corrects its samples on its own step instead of dropping them, so its regressions keep samples from before the step, and the carry lasts until each one's span has passed it, at chrony's longest polls for hours; a step of 1 s or more faults readings `Unsynchronized` for that time. This cost is accepted: it stays sound, and operators limit `makestep` to startup, as `makestep 1 3`, before a service reads the clock.

## Open questions

1. **What counts as a disagreement.** In NTP cross-check mode: whether a disagreement is a kernel reading that doesn't overlap the `NtpClock`'s, how often the check runs, and when a step stops being in doubt.
2. **Whether NTP cross-check mode also reads chrony where it can.**
