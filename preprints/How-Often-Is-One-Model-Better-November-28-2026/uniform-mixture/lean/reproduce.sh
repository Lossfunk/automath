#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake update
lake exe cache get
lake env bash -c '
  set -euo pipefail
  export LEAN_PATH=".${LEAN_PATH:+:$LEAN_PATH}"
  while IFS= read -r name; do
    lean -o "$name.olean" "$name.lean"
  done < build-order.txt
'
