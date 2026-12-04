#!/usr/bin/env bash
set -euo pipefail
m="$(realpath "$1")"
test "$(git -C "$m" rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
test "$(lean --version | cut -d, -f1)" = 'Lean (version 4.19.0'
export LEAN_PATH="$(find "$m/.lake" -type d -path '*/build/lib/lean' | paste -sd:)"
python "$(dirname "$0")/extra.py" "$m" >&2
lean "$(dirname "$0")/Counts.lean"
