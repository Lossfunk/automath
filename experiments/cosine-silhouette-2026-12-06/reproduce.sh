#!/usr/bin/env bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 LOKY_MAX_CPU_COUNT=4
export MPLCONFIGDIR="$PWD/mplconfig" PYTEST_DISABLE_PLUGIN_AUTOLOAD=1
if [ ! -e twenty.tar.gz ]; then
  curl -fLsS https://ndownloader.figshare.com/files/5975967 -o twenty.tar.gz
fi
echo '8f1b2514ca22a5ade8fbb9cfa5727df95fa587f4c87b786e15c759fa66d95610  twenty.tar.gz' | sha256sum -c
python diagonal_checks.py
python bench.py edges
python patch_checks.py
python release_tests.py diagonal
python release_tests.py speed
python paired.py
for w in full hash; do
  for m in stock sparse dense cached_pairwise; do
    python bench.py "$m" "$w"
  done
done
