#!/usr/bin/env bash
set -euo pipefail
for f in camera coins cell; do
  curl -fsSL --max-time 120 "https://raw.githubusercontent.com/scikit-image/scikit-image/v0.26.0/src/skimage/data/$f.png" -o "$f.png"
done
curl -fsSL --max-time 120 https://gitlab.com/scikit-image/data/-/raw/2cdc5ce89b334d28f06a58c9f0ca21aa6992a5ba/cells3d.tif -o cells3d.tif
sha256sum -c SHA256SUMS
g++ -std=c++20 -O3 -march=native -fopenmp ball.cpp -o ball
g++ -std=c++20 -O3 -march=native -fopenmp volume.cpp -o volume
./ball 1 test | tee image-test.log
./volume 1 test | tee volume-test.log
export OMP_DYNAMIC=false
python replay.py "${1:-4}" 3 | tee replay.log
python replay_volume.py "${1:-4}" | tee volume.log
