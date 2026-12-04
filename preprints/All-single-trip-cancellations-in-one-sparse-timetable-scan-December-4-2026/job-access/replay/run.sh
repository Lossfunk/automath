#!/usr/bin/env bash
set -euo pipefail
sha256sum -c SHA256SUMS
export OPENBLAS_NUM_THREADS=1
python prepare.py | tee prepare.log
python walk.py | tee walk.log
python adapt.py
g++ -std=c++20 -O3 -march=native -fopenmp access.cpp -o access
./access test | tee random.log
if [[ -n ${CPU:-} ]]; then taskset -c "$CPU" ./access mbta-20261201.txt walk.txt
else ./access mbta-20261201.txt walk.txt; fi | tee exact.log
python minute.py
if [[ -n ${CPU:-} ]]; then taskset -c "$CPU" ./access mbta-20261201.txt walk-minute.txt
else ./access mbta-20261201.txt walk-minute.txt; fi | tee minute.log
