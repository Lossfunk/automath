#!/usr/bin/env bash
set -euo pipefail
curl -fsSL --max-time 120 https://raw.githubusercontent.com/scikit-image/scikit-image/v0.26.0/src/skimage/data/astronaut.png -o astronaut.png
curl -fsSL --max-time 120 https://gitlab.com/scikit-image/data/-/raw/2cdc5ce89b334d28f06a58c9f0ca21aa6992a5ba/cells3d.tif -o cells3d.tif
sha256sum -c SHA256SUMS
g++ -std=c++20 -O3 -march=native -ffp-contract=off -fopenmp -shared -fPIC native.cpp -o native.so
python replay.py test | tee controls.log
export OMP_DYNAMIC=false
for pair in "issue 20" "issue 50" "rgb 20" "thin 20" "thick 5"; do
  read -r kind radius <<<"$pair"
  for mode in shape contrast native native-contrast stock; do
    reps=3
    if [[ "$kind $radius $mode" == "issue 50 stock" ]]; then reps=1; fi
    python replay.py "$kind" "$radius" "$mode" "${1:-4}" "$reps"
  done
done | tee timings.jsonl
python - <<'PY'
import collections, json
h=collections.defaultdict(set)
for line in open('timings.jsonl'):
    r=json.loads(line); h[r['kind'],r['radius']].add(r['sha256'])
assert len(h)==5 and all(len(v)==1 for v in h.values())
print("All five groups have identical output hashes across every mode.")
PY
