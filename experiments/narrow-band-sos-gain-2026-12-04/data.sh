#!/usr/bin/env bash
set -euo pipefail
curl -fLsS https://raw.githubusercontent.com/scipy/dataset-ecg/main/ecg.dat -o ecg.dat
sha256sum -c SHA256SUMS
