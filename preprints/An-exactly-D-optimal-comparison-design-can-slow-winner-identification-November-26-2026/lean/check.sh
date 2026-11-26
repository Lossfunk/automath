#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 ]]; then
  echo "Usage: $0 /absolute/or/relative/path/to/mathlib-v4.19.0" >&2
  exit 2
fi
mathlib=$(cd "$1" && pwd)
src=$(cd "$(dirname "$0")" && pwd)
cd "$mathlib"
lake env lean --version
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
modules=(RobustD UniformComparison UniformMatrix UniformOptimal TwinMatrix TwinInfo TwinTrace FiniteBayes IIDBayes DirectVote TwinChoice TwinOptimal TwinRisk StrictTangent TwinFinal TwinConsequences)
for f in "${modules[@]}"; do
  lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean --root="$2" -o "$1/$3.olean" "$2/$3.lean"'     sh "$out" "$src" "$f"
done
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean --root="$2" "$2/TwinConsequences.lean"'   sh "$out" "$src"
