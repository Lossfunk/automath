#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp "$here/"*.lean "$tmp/"
cd "$tmp"
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
for f in Relative Product Finite Sharp CDF; do
    lean -o "$f.olean" "$f.lean"
done
