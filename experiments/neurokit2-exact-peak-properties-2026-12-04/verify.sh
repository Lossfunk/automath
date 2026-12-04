#!/usr/bin/env bash
set -euo pipefail
# Pass the path to a mathlib checkout at c44e0c8ee63ca166450922a373c7409c5d26b00b.
MATHLIB="$(realpath "$1")"
test "$(git -C "$MATHLIB" rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
export LEAN_PATH="$(find "$MATHLIB/.lake" -type d -path '*/build/lib/lean' | paste -sd:)"
test "$(lean --version | cut -d, -f1)" = "Lean (version 4.19.0"
lean "$(dirname "$0")/StrictNeighbors.lean"
