#!/usr/bin/env bash
set -euo pipefail
m=${MATHLIB_DIR:-../residual-audit/mathlib4}
lean=${LEAN:-../residual-audit/toolchain/lean-4.19.0-linux/bin/lean}
export LEAN_PATH="$(find "$m/.lake" -type d -path '*/build/lib/lean' | paste -sd:)"
"$lean" Mesh.lean
"$lean" Series.lean
