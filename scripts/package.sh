#!/usr/bin/env bash
# The one definition of a release's package, so scripts/reproducible.sh
# checks the same packaging that release.yml signs.
set -euo pipefail

cd "$(dirname "$0")/.."
cargo package --locked
