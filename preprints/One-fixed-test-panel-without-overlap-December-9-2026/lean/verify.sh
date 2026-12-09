#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")"; pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
cp "$src/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:${LEAN_PATH:-}"
lean --version
for f in Clip Lift Tree Adaptive Profile Upper Samples Convert Amplify Main; do
  lean -o "$f.olean" "$f.lean"
done
lean Audit.lean
