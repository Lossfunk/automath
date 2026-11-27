#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
mathlib="$(cd "${1:?Pass a mathlib v4.19.0 checkout with its built cache}" && pwd)"
temp="$(mktemp -d)"
trap 'rm -rf "$temp"' EXIT
cd "$mathlib"
export BAND_SRC="$here/Lean" BAND_WORK="$temp"
lake env bash -c '
  set -euo pipefail
  export LEAN_PATH="$BAND_WORK:$LEAN_PATH"
  run() { lean -j 1 --root="$BAND_SRC" -o "$BAND_WORK/$1.olean" "$BAND_SRC/$1.lean"; }
  export -f run
  for m in DataBand DataTrees Core Lower Masks BandConnect BandPaths; do run "$m"; done
  for k in {0..16}; do run "DataRow$k"; done
  run RowSet
  printf "%s\n" TreesCheck CoverCheck PathCheck{0..16} | xargs -P "${LEAN_JOBS:-2}" -n 1 bash -c '\''run "$1"'\'' bash
  for m in Main ExposedOrder ExposedChain Final; do run "$m"; done
'
