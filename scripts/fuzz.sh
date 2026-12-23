#!/usr/bin/env bash
# The target is named because a prebuilt cargo-fuzz defaults to musl,
# which the address sanitizer can't build for. Debug assertions and
# overflow checks are on, which release builds leave off.
set -euo pipefail

seconds="${1:?usage: scripts/fuzz.sh <seconds per target>}"
cd "$(dirname "$0")/.."
# An NTP reply is 48 bytes, and the 16 before it are the send and receive
# times. The NTS inputs go up to 64 KiB to reach the size caps: a key
# exchange response's, and an extension field's. Odd-first inputs to
# nts_verify are sealed, so the cookie parsing behind the authenticator is
# reached too. A chrony reply is at most 104 bytes, after a byte that picks
# its kind.
for target in ntp:64 nts_ke:65536 nts_fields:65536 nts_verify:65536 chrony:128; do
  name="${target%%:*}"
  mkdir -p "fuzz/corpus/$name"
  echo "fuzzing $name for ${seconds}s"
  cargo "+${NIGHTLY:?set NIGHTLY to the pinned nightly}" fuzz run \
    --debug-assertions --target x86_64-unknown-linux-gnu "$name" \
    "fuzz/corpus/$name" -- \
    -max_len="${target#*:}" -max_total_time="$seconds"
done
