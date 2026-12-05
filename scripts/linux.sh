#!/usr/bin/env bash
# Runs a cargo command for the Linux target, in a podman container with the
# repository mounted, so the Linux-only code compiles and tests on Windows.
#
#   scripts/linux.sh clippy --all-targets --all-features --locked
#   scripts/linux.sh test --locked
#   scripts/linux.sh mutants -f src/linux.rs
#   scripts/linux.sh kani
#
# Named volumes keep the toolchain, the cargo registry and the build output
# between runs, apart from the Windows target directory.
set -euo pipefail

repo="$(cd "$(dirname "$0")/.." && pwd -W 2>/dev/null || pwd)"

# cargo-mutants builds each parallel job in its own copy of the tree, so it
# keeps the build output there; a shared target directory would let the
# jobs overwrite each other's test binaries.
target=(-e CARGO_TARGET_DIR=/target)
if [ "${1:-}" = mutants ]; then
  target=()
fi

# Kani's assert! ends in a semicolon, which the warnings denied reject as a
# future error.
rustflags=(-e RUSTFLAGS="${RUSTFLAGS:--D warnings}")
if [ "${1:-}" = kani ] && [ -z "${RUSTFLAGS:-}" ]; then
  rustflags=()
fi

"$(dirname "$0")/podman.sh"
MSYS_NO_PATHCONV=1 exec podman run --rm \
  -v "$repo:/work" \
  -v bounded-clock-cargo:/usr/local/cargo/registry \
  -v bounded-clock-rustup:/usr/local/rustup \
  -v bounded-clock-target:/target \
  -v bounded-clock-tools:/tools \
  -e KANI_HOME=/tools/kani \
  -e PATH=/tools/bin:/usr/local/cargo/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin \
  "${target[@]}" \
  "${rustflags[@]}" \
  -w /work \
  docker.io/library/rust:1 \
  cargo "$@"
