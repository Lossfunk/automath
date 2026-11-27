#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
mathlib="$(cd "${1:?Pass a mathlib v4.19.0 checkout with its built cache}" && pwd)"
temp="$(mktemp -d)"
trap 'rm -rf "$temp"' EXIT
cd "$mathlib"
export SPLIT_SRC="$here/Lean" SPLIT_WORK="$temp"
lake env bash -c '
  set -euo pipefail
  export LEAN_PATH="$SPLIT_WORK:$LEAN_PATH"
  for m in Dyadic Rank Size Compress Sparse QueueCompress Digest Streaming \
      SplitScore SplitGuarantee Query MSE MainSplit Events Gini Misclass; do
    lean -j 1 --root="$SPLIT_SRC" -o "$SPLIT_WORK/$m.olean" "$SPLIT_SRC/$m.lean"
  done
'
