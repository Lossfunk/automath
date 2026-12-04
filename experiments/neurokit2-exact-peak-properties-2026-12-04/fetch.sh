#!/usr/bin/env bash
set -euo pipefail
curl -fLsS https://raw.githubusercontent.com/scipy/dataset-ecg/main/ecg.dat -o ecg.dat
for name in 14046.hea 14046.dat; do
  curl -fLsS "https://physionet.org/files/ltdb/1.0.0/$name" -o "$name"
done
sha256sum --check data.sha256
