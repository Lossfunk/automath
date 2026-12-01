#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
lake update
lake exe cache get
lake env bash -eu -c '
export LEAN_PATH=".:${LEAN_PATH:-}"
while IFS= read -r src; do
  printf "Checking %s\n" "$src"
  lean -o "$src.olean" "$src.lean"
done < build-order.txt
'
