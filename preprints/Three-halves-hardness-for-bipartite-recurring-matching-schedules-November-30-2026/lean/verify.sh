#!/bin/bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:${LEAN_PATH:-}"
modules=(Saturation Reduction Graph Load Locked Release)
lean --version
(cd "$here"; sha256sum -c SHA256SUMS.txt)
for name in "${modules[@]}"; do
  printf '\nChecking %s\n' "$name"
  lean --root="$here" -o "$build/$name.olean" "$here/$name.lean"
done
(cd "$here"; sha256sum -c SHA256SUMS.txt)
printf '\nClean build passed: all %s modules.\n' "${#modules[@]}"
