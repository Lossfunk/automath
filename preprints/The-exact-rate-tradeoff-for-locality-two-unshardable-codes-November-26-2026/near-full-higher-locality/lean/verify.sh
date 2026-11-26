#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
parent="$(cd "$here/../.." && pwd)"
[ -z "${BASE_PARENT:-}" ] || parent="$(cd "$BASE_PARENT" && pwd)"
base="${BASE_LEAN:-$parent/lean}"
packing="${PACKING_LEAN:-$parent/fixed-alphabet-bound/lean}"
poly="${POLY_LEAN:-$parent/polynomial-alphabet/lean}"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:${LEAN_PATH:-}"
compile() {
  local directory="$1"
  shift
  for m in "$@"; do
    printf 'Checking %s\n' "$m"
    lean --root="$directory" -o "$build/$m.olean" "$directory/$m.lean"
  done
}
compile "$base" Code RecoveryGraph Assemble Balance Converse CodeConverse \
  GreedyAnchors OffsetSpan RecoveryLinear GenericCode BalancedLayout Optimum Final Curve
compile "$packing" Weighted Balls LowDegree
compile "$poly" PrescribedRS FieldTower CurvePolynomial PracticalCurve
compile "$here" NearFull NearFullField SharperLength CyclicThree OneRedundant Examples
lean --root="$here" "$here/SharperLength.lean"
lean --root="$here" "$here/Examples.lean"
