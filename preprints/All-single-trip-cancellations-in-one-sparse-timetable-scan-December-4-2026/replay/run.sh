#!/usr/bin/env bash
set -euo pipefail
curl -fsSL --max-time 180 https://cdn.mbtace.com/archive/20261124.zip -o mbta.zip
printf '%s\n' 'b863aa41c93c3c3ac7ebf6058c4410bc0001424dda3b93c4f75881ce070332af  mbta.zip' | sha256sum -c -
python prepare.py
g++ -std=c++20 -O3 -march=native -fopenmp scan.cpp -o scan
./scan 1 test | tee random.log
for d in 20261201 20261128; do
  if [[ -n ${CPU:-} ]]; then taskset -c "$CPU" ./scan 1 "mbta-$d.txt" 5
  else ./scan 1 "mbta-$d.txt" 5; fi | tee "reported-$d.log"
done
./scan 4 full mbta-20261201.txt | tee full.log
