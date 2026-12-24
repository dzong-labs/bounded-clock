---
title: Each input to the clock is trusted only as far as its source
type: note
summary: Time servers are trusted for the time only as a majority and for a leap second one at a time, the network path and the resolver not at all, an NTS key exchange server only for its own cookies, and the host and the calling service in full.
status: evolving
created: 2026-12-02
---

# Each input to the clock is trusted only as far as its source

A reading promises that actual time lies between `earliest` and `latest`. The clock takes input from six sources, and each is trusted only as far as the table says. The [assurance case](assurance-case.md) argues from this model that the clock's security requirements hold. A review asks of each change whether it lets a source control more than its row allows.

| Source | Trust | What it may control |
| --- | --- | --- |
| Network path | None | Delay, loss and reordering of every packet. Over plain NTP, the content of replies and Kiss-o'-Death packets too. |
| Name resolver | None | Which addresses a server name resolves to, and how long a lookup takes. |
| Time server | For the time, only as part of a majority; for a leap second, alone | Its own answer: the time, its root delay and dispersion, and Kiss-o'-Death codes. Its leap indicator, which faults reads around a month's end but can't move a reading. On a `CrossCheckClock`, one accepted server's false leap suspends the check from the month's end until a sync clears it. |
| NTS key exchange server | Only for its own association | The cookies, the NTP server and port it names, and the response's records, within the size limits. |
| Calling service | Full | Which servers to ask, whether they use NTS, the trust roots, the resolver and the time source. |
| Host | Full | The system, monotonic and unslewed clocks, the kernel's error bound, and chrony or another time service. |

A `CrossCheckClock` takes input from both the host and the time servers, and where its two readings are apart it serves NTP's. A majority of lying servers, or over plain NTP an attacker on the path, therefore moves its readings even on a host whose kernel is right, and widens the kernel side's reading until chrony has measured, or past 1 s. The check protects the other way only while NTP answers: a kernel reading apart from NTP's isn't served. An attacker on the NTP path can drop replies until NTP faults, after which the kernel's reading is served with `unchecked` set, or delay them so that NTP's reading widens and a larger kernel error overlaps it, with `unchecked` `None` ([E50](../assume-guarantee.md)). Where chrony can't be read or the kernel isn't synchronized at construction, the clock is an `NtpClock` for the life of the process, which only the `SystemClock` variant shows.

## The network path

An attacker on the path can delay, drop or replay packets, and over plain NTP can forge replies.

- A delayed reply has a longer round trip, and the bound counts half the round trip, so delay widens a reading rather than moves it off actual time.
- A reply must answer the request: over plain NTP its origin time must match the request's transmit time, and over NTS it must echo the request's unique identifier and verify under the association's key. A datagram that doesn't is skipped.
- Over NTS, a forged or altered reply fails AES-SIV verification and is skipped. Over plain NTP, a forged reply is one server's answer, which the majority outvotes.
- A Kiss-o'-Death over plain NTP isn't authenticated, so it holds a server for at most 1024 s, and the sync asks held servers anyway when fewer than three are askable. An `NTSN` kiss is honored only when it echoes the request's unique identifier.

## The name resolver

A resolver can send a name to any address. Over NTS, the key exchange checks the server's certificate against the name, so a wrong address fails the exchange. Over plain NTP, a wrong address is one server's answer, outvoted like a forged one. A lookup that hangs holds at most three threads a name in a server list, and every query keeps its deadline.

## Time servers

A server can lie about the time. The clock needs answers from at least three servers and keeps the interval a majority of them cover, so up to `(n − 1) / 2` of `n` answering servers can be wrong and the reading still holds actual time; a liar whose range overlaps the rest can widen it, not move it, and can widen it past the largest bound a reading allows, so the clock reports `Unsynchronized` rather than a wrong time. Past that, the sync fails with `Disagree`, and the window keeps its earlier samples, whose bounds keep growing. A deployment gives servers from independent operators, so no one operator holds a majority.

## NTS key exchange servers

A key exchange server is authenticated by TLS 1.3 against Mozilla's roots, or a private root with `trusting_only`. It can still send any records: the response is refused past 64 KiB, an unknown critical record fails the exchange, the client keeps at most eight cookies, and the whole exchange has 5 s.

## The calling service and the host

The service chooses the servers, the roots and whether NTS is used. `Servers::new` asks plain NTP servers, which an attacker on the path can answer; a production list is all NTS. The host's clocks, its kernel and its time service are trusted: `LinuxClock` takes the kernel's bound as given, and adds only the steps it can see against the monotonic clock, which it holds until chrony's reports show chrony has measured after them, and what the uncertainty of the moments it compares could hide. Those reports come over UDP from `127.0.0.1:323` or `[::1]:323`, on a socket connected to that address, and a reply must echo a random sequence number. A local process that can bind port 323 while chronyd isn't running, as where unprivileged ports start at 0 in a container, can answer in chrony's place and release a carry early. Anyone who controls the host controls the clock.

## Errors

Errors name servers, record types and error codes, never a key or a cookie. `Association`'s `Debug` shows how many cookies it holds and the server, never the keys.
