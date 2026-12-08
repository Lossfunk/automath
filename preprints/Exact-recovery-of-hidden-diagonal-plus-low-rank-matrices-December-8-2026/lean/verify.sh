#!/usr/bin/env bash
# Invoke through lake env in the pinned mathlib checkout.
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp "$here/"*.lean "$tmp/"
cd "$tmp"
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
for f in Core Sampling Structure Echelon Seed Recovery Algorithm Product; do
  lean -o "$f.olean" "$f.lean"
done
