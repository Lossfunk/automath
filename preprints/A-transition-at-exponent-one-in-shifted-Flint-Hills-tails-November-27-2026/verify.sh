#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
mathlib="$(cd "${1:?Pass a mathlib v4.19.0 checkout with its built cache}" && pwd)"
temp="$(mktemp -d)"
trap 'rm -rf "$temp"' EXIT
cd "$mathlib"
export FLINT_SRC="$here/Lean" FLINT_WORK="$temp"
lake env bash -c '
  set -euo pipefail
  export LEAN_PATH="$FLINT_WORK:$LEAN_PATH"
  for m in GridTail FinitePoles TailSumBound TailTransfer SineLocal SineRemainder     SinePrefixTail SineInfiniteTail SineArithmetic SineInterpretation     PhaseLocal PhasePolesTail PhaseIrrational PhaseGrid PhaseInfinite     PhaseConcavity PhaseGroup PhaseGap PhaseZero PhaseFinal PhaseProbability \
    WeakInterpolation PhaseAllRemainder PhaseAllTransfer PhaseAllClassification \
    PhaseConvexity PhaseConvexGap PhaseConvexZero PhaseAllFinal; do
    lean -j 1 --root="$FLINT_SRC" -o "$FLINT_WORK/$m.olean" "$FLINT_SRC/$m.lean"
  done
'
