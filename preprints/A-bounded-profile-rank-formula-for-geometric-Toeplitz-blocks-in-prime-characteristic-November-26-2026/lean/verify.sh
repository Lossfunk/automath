#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:${LEAN_PATH:-}"
for m in Residues ToeplitzKernel SparseKernel HassePowers ModularMoments ModularKernel LucasSplit PascalJet LocalSystems Coupling ModularRank ModularPaperBlock Digits SupportPatterns LocalCompression GroupWeights Profiles FinalRank; do
  printf '%s\n' "Checking $m"
  lean --root="$here" -o "$build/$m.olean" "$here/$m.lean"
done
printf '%s\n' 'Independent recheck of FinalRank.lean'
lean --root="$here" "$here/FinalRank.lean"
