#!/usr/bin/env bash
set -euo pipefail
base=https://huggingface.co/datasets/probkit/CalArena/resolve/c2d20acde32ad811aa0a86f7452e106213e29cf2
curl -fsSL --max-time 180 "$base/tabrepo-binary.h5" -o cal.h5
curl -fsSL --max-time 30 https://raw.githubusercontent.com/probkit/CalArena/fa8b57ec589b14d05a883afc16f6e327fbc98d02/calibration_benchmarks/tabrepo-binary-experiments.csv -o experiments.csv
sha256sum -c SHA256SUMS
g++ -std=c++20 -O3 -march=native -fPIC -shared ap.cpp -o ap.so
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python replay.py test | tee controls.log
python replay.py report | tee timing.jsonl
python bias-control.py | tee bias-control.log
python stock-compatible.py | tee compatible.log

python verify-compatible.py | tee verify-compatible.log
