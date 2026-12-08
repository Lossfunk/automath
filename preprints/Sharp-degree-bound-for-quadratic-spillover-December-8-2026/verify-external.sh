#!/bin/sh
set -eu
export LEAN_PATH="$(pwd)${LEAN_PATH:+:${LEAN_PATH}}"
for src in Spillover Walsh Bound Polynomial Network Sharp Lower Mean Bicliques TestRate; do
  rm -f "$src.olean" "$src.ilean"
done
for src in Spillover Walsh Bound Polynomial Network Sharp Lower Mean Bicliques TestRate; do
  "${LEAN:-lean}" -o "$src.olean" "$src.lean"
done
