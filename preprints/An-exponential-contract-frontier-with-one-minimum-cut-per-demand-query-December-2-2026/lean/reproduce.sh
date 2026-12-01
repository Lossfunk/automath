#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
lake update
lake exe cache get
lake env bash -eu -c '
export LEAN_PATH=".:${LEAN_PATH:-}"
while IFS= read -r m; do
  printf "Checking %s\n" "$m"
  lean -o "$m.olean" "$m.lean"
done < build-order.txt
'
