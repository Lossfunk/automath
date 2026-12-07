#!/bin/sh
set -eu
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
g++ -O3 -std=c++20 -Wall -Wextra -fPIC -shared rank.cpp -o rank.so
python -u replay.py
python -u survival.py
s=$(mktemp -d "$PWD/paired-source.XXXXX")
tar xzf moocore-src.tgz -C "$s"
local="$s/moocore-$(cat moocore-revision.txt)"
cp "$local/c/pareto.c" "$s/pareto.original.c"
patch --batch --fuzz=0 -d "$local" -p1 < moocore-hybrid.patch
cp "$local/c/pareto.c" "$s/pareto.hybrid.c"
for variant in original hybrid; do
  gcc -O3 -DDEBUG=0 -DNDEBUG -D_GNU_SOURCE -fPIC -shared -Wl,--no-undefined -I"$local/c" \
    moo_bridge.c "$s/pareto.$variant.c" "$local/c/nondominated.c" "$local/c/treap2d_fixed_size.c" -lm -o direct-"$variant".so
done
python -u paired_moocore.py
if command -v java >/dev/null; then
  python - <<'PY'
import numpy as np
from replay import epa,llm,native
for name,x in [('epa',epa()),('llm',llm())]:
    np.savetxt(name+'-jfb-input.csv',np.c_[x,native(x)],fmt=['%.17g','%.17g','%.17g','%d'],delimiter=',')
PY
  java --class-path jfb.jar CompareJFB.java epa-jfb-input.csv llm-jfb-input.csv
fi
lean Depth.lean
