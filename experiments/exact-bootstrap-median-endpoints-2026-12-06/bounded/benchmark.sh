#!/usr/bin/env bash
set -euo pipefail
d="${1:-..}"
for s in danish red white small; do
 for ((k=0;k<9;k++)); do
  if ((k%2)); then modes=(gmp bounded); else modes=(bounded gmp); fi
  for mode in "${modes[@]}"; do ./compare "$d/$s.txt" "$mode" | sed "s/^/$s /"; done
 done
done
