#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:${LEAN_PATH:-}"
for m in Code RecoveryGraph Assemble Balance Converse CodeConverse ZeroRedundancy Marker BinaryLocal BinaryCurve AllLocalities HigherUnit BinaryStar BinaryJump BinaryTwoMessage; do
  printf 'Checking %s\n' "$m"
  lean --root="$here" -o "$build/$m.olean" "$here/$m.lean"
done
for m in BinaryCurve HigherUnit BinaryJump BinaryTwoMessage; do
  printf 'Independent rerun of %s\n' "$m"
  lean --root="$here" "$here/$m.lean"
done
