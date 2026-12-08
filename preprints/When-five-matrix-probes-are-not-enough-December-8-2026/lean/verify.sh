#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")"; pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
cp "$src/"*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:${LEAN_PATH:-}"
lean --version
lean -o Barrier.olean Barrier.lean
lean -o Pack.olean Pack.lean
lean Audit.lean
