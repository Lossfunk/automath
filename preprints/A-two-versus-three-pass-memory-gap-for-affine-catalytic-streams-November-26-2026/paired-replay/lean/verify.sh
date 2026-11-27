#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
base="$(cd "${BASE_LEAN:-$here/../../lean}" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:${LEAN_PATH:-}"
printf 'Checking SignRank\n'
lean --root="$base" -o "$build/SignRank.olean" "$base/SignRank.lean"
for m in PairedReplay Bank Features PrimeCert PhysicalReplay Centered CertifiedExample; do
  printf 'Checking %s\n' "$m"
  lean --root="$here" -o "$build/$m.olean" "$here/$m.lean"
done
lean --root="$here" "$here/CertifiedExample.lean"
