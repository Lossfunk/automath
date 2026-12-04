#!/usr/bin/env bash
set -euo pipefail
m=https://raw.githubusercontent.com/cran/matrixCorr/cdb6a60300eb3cbcc25f4fa76f42cf015caa83b3/src
curl -fsSL "$m/spearman.cpp" -o stock.cpp
curl -fsSL "$m/matrixCorr_detail.h" -o detail.h
curl -fsSL "$m/correlation_math.h" -o correlation_math.h
curl -fsSL https://raw.githubusercontent.com/cran/spearmanCI/00cb611abc194ce4863c09a2a8230f74fe13451a/data/fire.RData -o fire.RData
curl -fsSL https://raw.githubusercontent.com/cran/fitdistrplus/350e11f57e846fb8b5c29dd4f469bbd2f7346009/data/danishmulti.rda -o danishmulti.rda
curl -fsSL 'https://archive.ics.uci.edu/static/public/186/wine+quality.zip' -o winequality.zip
sha256sum -c SHA256SUMS
python prepare.py
python extract.py
flags=()
if [[ -n ${ARMADILLO_INCLUDE:-} ]]; then flags=(-I "$ARMADILLO_INCLUDE"); fi
g++ -std=c++20 -O3 -march=native "${flags[@]}" replay.cpp -o replay
for t in fire full white; do
  if [[ -n ${CPU:-} ]]; then
    taskset -c "$CPU" ./replay "$t.txt" | tee "$t.log"
  else
    ./replay "$t.txt" | tee "$t.log"
  fi
done
