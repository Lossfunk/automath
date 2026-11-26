#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
parent="$(cd "${BASE_LEAN:-$here/../../lean}" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:${LEAN_PATH:-}"
for m in Code RecoveryGraph Assemble Balance Converse CodeConverse GreedyAnchors OffsetSpan RecoveryLinear GenericCode BalancedLayout Optimum Final Curve; do
  printf 'Checking parent module %s\n' "$m"
  lean --root="$parent" -o "$build/$m.olean" "$parent/$m.lean"
done
for m in PrescribedRS FieldTower CurvePolynomial PracticalCurve; do
  printf 'Checking new module %s\n' "$m"
  lean --root="$here" -o "$build/$m.olean" "$here/$m.lean"
done
lean --root="$here" "$here/FieldTower.lean"
lean --root="$here" "$here/PracticalCurve.lean"
