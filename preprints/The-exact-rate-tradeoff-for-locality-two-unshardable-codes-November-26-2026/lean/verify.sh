#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:${LEAN_PATH:-}"
for m in Code RecoveryGraph Assemble Balance Converse CodeConverse GreedyAnchors OffsetSpan RecoveryLinear GenericCode BalancedLayout Optimum Final Curve; do
  printf 'Checking %s\n' "$m"
  lean --root="$here" -o "$build/$m.olean" "$here/$m.lean"
done
printf '%s\n' 'Independent reruns of Final.lean and Curve.lean'
lean --root="$here" "$here/Final.lean"
lean --root="$here" "$here/Curve.lean"
