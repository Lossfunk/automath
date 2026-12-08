#!/usr/bin/env bash
set -euo pipefail
# LEAN_PATH must already include compiled pinned mathlib and its dependencies.
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for module in HolePotential Phase Offline TraceIndex MixedCore Escrow LocalPolicy Selector Telescope ExactPhase Transfer MaskTree PrefixBound MixedRate Timeline RobustCore Robust Global; do
  lean -o "$build/$module.olean" "$module.lean"
done
