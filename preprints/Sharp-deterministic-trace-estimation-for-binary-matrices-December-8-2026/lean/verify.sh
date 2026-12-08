#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for module in TensorBase Interpolation Upper Lower Positive; do
  lean -o "$build/$module.olean" "$module.lean"
done
