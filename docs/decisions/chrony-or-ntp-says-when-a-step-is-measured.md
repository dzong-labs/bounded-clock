---
title: chrony or NTP says when a step is measured
type: decision
summary: "LinuxClock stops taking drops of the kernel's bound as a sign that chrony has measured a step. The operator configures chrony mode, which reads chrony's tracking report over its local command socket, or NTP cross-check mode, which checks the kernel against the clock's own NTP sync."
status: evolving
created: 2026-12-22
---

# chrony or NTP says when a step is measured

`LinuxClock` widens each reading by the steps the kernel's bound doesn't cover, the carry. The carry holds a step until a source outside the kernel shows that the step has been measured: chrony, through its `tracking` report, or the clock's own NTP sync. The operator chooses which in configuration; the library doesn't choose at runtime. This is the design for [#59](https://github.com/dzong-labs/bounded-clock/issues/59).

## The problem

[The Linux clock](../specs/clock.md#the-linux-clock) reads the kernel's `maxerror`, which chrony keeps. When something other than chrony steps the system clock, such as `date -s`, a hypervisor's guest agent or `ntpdate`, the kernel clears its NTP state: it sets `STA_UNSYNC`, and `maxerror` to 16 s. chrony doesn't detect a step under 10 s. Its next write to the kernel restores its cached status, synchronized, with its old `maxerror`. From then on it rewrites `maxerror` from its own estimate on every synced packet, before it has measured the step. The kernel's bound therefore gives no sign that chrony has measured a step.

The carry starts to decay at the second drop of the kernel's bound, on the premise that by then chrony has measured the step. Both drops can come before any measurement, so the carry is gone within about 12 times the step while the clock is still off by about the step, and readings miss actual time without a fault. A process that starts in that window trusts the stale bound with no carry at all.

## The decision

The operator configures one of two modes.

**chrony mode** needs no network. `LinuxClock` reads chrony's `tracking` report over chrony's local command socket. Two of its fields matter: `Ref time`, when chrony last processed a measurement from its reference source, and `System time`, the offset between chrony's estimate of actual time and the system clock, which chrony is still slewing out. The carry holds a step until chrony has measured after it, in place of the rule of two drops. The project takes on the dependency on chrony's command socket and maintains it.

**NTP cross-check mode** needs the operator to open the network to NTP servers and configure them. `SystemClock` keeps its own `NtpClock` sync, for example from the refresher, and checks the kernel's readings against it. A disagreement counts as a step. While a step is in doubt, `SystemClock` serves the `NtpClock`'s readings. The cross-check doesn't depend on having seen the step, so it also covers a process started after a step that nothing has measured. The network access and the server configuration are the operator's cost.

**When chrony's socket can't be reached at construction**, the clock fails fast. `SystemClock::detect`, and any constructor of `LinuxClock`, returns an error rather than a clock. Where the configuration allows NTP, the clock falls to NTP instead. Otherwise the error says the clock can't continue. It is fatal, not transient, and a caller must not retry it as it would a fault. The library never panics.

**When chrony's socket becomes unreachable after construction**, as while chrony restarts, the loss is transient, never fatal. Readings fault until chrony is reachable again, or serve NTP where the configuration allows. Which fault a reading returns is left to the implementation. The clock only reports the fault: `now()` returns it, and a `wait` resolves `Err` at the first fault, as G6 and E36 say. What to do then belongs to the caller, such as rejecting a write it can't commit-wait, or falling back to a maximum wait of its own.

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

## Open questions

The implementation pull requests settle these, along with the configuration API, the error's type and name, the fault a reading returns while chrony is unreachable, and the wording of A12, the assumption taken of chrony, in [assume-guarantee](../assume-guarantee.md).

1. **How the mode is configured.** Where the choice lives: in `Servers`, a new configuration type or the constructor. Whether there is a default, or a missing choice is an error. Whether NTP cross-check mode also reads chrony where it can.
2. **What "measured after the step" means.** A `Ref time` later than the step is necessary but may not be enough. chrony's regression may take in only part of a step at first, through the samples before the step and the combination of sources, as #59 found. The pull request settles whether the carry is released at the first measurement after the step, held until `System time` and the kernel's bound cover it, or decays from that point. It also settles how to compare `Ref time` with the step's moment. `Ref time` is a UTC time by chrony's estimate. The clock records the step's moment on the system and monotonic clocks, and the system clock stepped between the two. A step chrony makes itself rests on a measurement processed before it, so the carry would hold until chrony's next one.
3. **Which socket, and its permissions.** chrony's Unix domain socket, `/var/run/chrony/chronyd.sock` by default, is accessible only to root and the chrony user. chrony also answers `tracking` on UDP port 323 at localhost, subject to `cmdallow`, without privilege. A container in its own network namespace reaches neither the host's socket nor the host's port unless the deployment shares them.
4. **What protocol, and its cost per read.** chrony documents the `tracking` report as `chronyc` prints it. The binary protocol `chronyc` speaks to `chronyd` is chrony's own, versioned with chrony, and not documented as a stable interface; running `chronyc -c tracking` instead spawns a process. A request on every `now()` puts a round trip to `chronyd` in every reading, where the spec reads the kernel under a short lock. Reading chrony only while a carry is held, or on a schedule, keeps it off the common path.
5. **The kernel's synchronized flag.** Without chrony's `rtcsync`, chrony never clears `STA_UNSYNC` on Linux, so today `SystemClock` always takes `NtpClock` there. Whether chrony mode still requires the kernel's flag, or takes chrony's leap status from `tracking`, and what [the Linux clock](../specs/clock.md#the-linux-clock) says about it.
6. **What counts as a disagreement.** In NTP cross-check mode: whether a disagreement is a kernel reading that doesn't overlap the `NtpClock`'s, how often the check runs, and when a step stops being in doubt.
7. **What the spec says of chrony's polls.** [The Linux clock](../specs/clock.md#the-linux-clock) says a large step can leave the clock `Unsynchronized` for up to two of chrony's polls. That rests on the rule of two drops and changes with it.
