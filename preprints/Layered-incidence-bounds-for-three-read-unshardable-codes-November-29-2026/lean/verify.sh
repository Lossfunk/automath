#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:${LEAN_PATH:-}"
for module in Code RecoveryGraph Assemble Balance Converse CodeConverse Weighted Balls LowDegree PrescribedRS GreedyAnchors OffsetSpan RecoveryLinear GenericCode BalancedLayout Optimum Final Curve CurvePolynomial NearFull SharperLength GeneralThreeReads ThirdLayer FieldTower PracticalCurve NearFullField Examples CubeBasics Cube31Slim CubeProduct; do
  printf 'Checking %s\n' "$module"
  lean --root="$here" -o "$build/$module.olean" "$here/$module.lean"
done
