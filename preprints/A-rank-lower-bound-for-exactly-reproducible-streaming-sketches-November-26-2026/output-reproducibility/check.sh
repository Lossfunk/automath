#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 ]]; then
  echo "Usage: $0 /path/to/mathlib-v4.19.0" >&2; exit 2
fi
mathlib=$(cd "$1" && pwd)
src=$(cd "$(dirname "$0")" && pwd)
core=$(cd "$src/../lean" && pwd)
cd "$mathlib"
lake env lean --version
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for f in Collision SpanBound RankBound StateCount Median; do
  lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean --root="$2" -o "$1/$3.olean" "$2/$3.lean"' sh "$out" "$core" "$f"
done
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean --root="$2" -o "$1/OutputProfile.olean" "$2/OutputProfile.lean" && lean --root="$2" "$2/OutputProfile.lean"' sh "$out" "$src"
