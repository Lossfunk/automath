#!/usr/bin/env bash
set -euo pipefail
# LEAN_PATH should contain the lib/lean directories of pinned mathlib and packages.
test "$("$1" --version | cut -d, -f1)" = "Lean (version 4.19.0"
"$1" "$(dirname "$0")/STLCutoff.lean"
