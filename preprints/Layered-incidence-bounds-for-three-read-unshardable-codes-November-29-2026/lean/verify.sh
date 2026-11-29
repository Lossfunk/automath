#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:${LEAN_PATH:-}"
for module in Code RecoveryGraph Assemble Balance Converse CodeConverse Weighted Balls LowDegree PrescribedRS GreedyAnchors OffsetSpan RecoveryLinear GenericCode BalancedLayout Optimum Final Curve CurvePolynomial NearFull SharperLength GeneralThreeReads ThirdLayer FieldTower PracticalCurve NearFullField Examples CubeBasics Cube31Slim CubeProduct FixedGap93 FixedGapFrontier GapEightBlock13 GapEightLayout GapEightConnected GapEightRooted GapEightPatch GapEightCubeBase GapEightSeed0 GapEightSeed1 GapEightSeed2 GapEightSeed3 GapEightSeed4 GapEightSeed5 GapEightSeed6 GapEightSeed7 GapEightSeed8 GapEightSeed9 GapEightSeed10 GapEightSeed11 GapEightSeed12 GapEightComplete GapEightFour GapEightSmall12 GapEightCyclic5 GapEightArc13 GapEightArc14 GapEightArc15 GapEightArc16 GapEightArc17 GapEightArc18 GapEightArc19 GapEightArc20 GapEightArc21 GapEightArcSplit GapEightArc22 GapEightArc23 GapEightArc24 GapEightFourComplete QuadraticSupport QuadraticRS QuadraticField QuadraticTypes QuadraticIntervals; do
  printf 'Checking %s\n' "$module"
  lean --root="$here" -o "$build/$module.olean" "$here/$module.lean"
done
