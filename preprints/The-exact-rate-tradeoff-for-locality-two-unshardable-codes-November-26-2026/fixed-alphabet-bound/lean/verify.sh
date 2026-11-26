#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:${LEAN_PATH:-}"
for m in Code RecoveryGraph Assemble Balance Converse CodeConverse GreedyAnchors OffsetSpan RecoveryLinear GenericCode BalancedLayout Optimum Final Curve Weighted Balls LowDegree ShapePacking PackingFinal; do
  printf 'Checking %s\n' "$m"
  lean --root="$here" -o "$build/$m.olean" "$here/$m.lean"
done
for m in ShapePacking PackingFinal; do
  printf 'Independent rerun of %s\n' "$m"
  lean --root="$here" "$here/$m.lean"
done
