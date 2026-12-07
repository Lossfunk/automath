#!/bin/sh
set -eu
cd "$(dirname "$0")"
base=https://raw.githubusercontent.com/Reference-LAPACK/lapack/v3.12.1
for f in dlatbs dpbcon dtbcon; do
  curl -fsSL --retry 2 "$base/SRC/$f.f" -o "$f.f"
done
curl -fsSL --retry 2 "$base/LICENSE" -o LAPACK-LICENSE
curl -fsSL --retry 2 https://raw.githubusercontent.com/scipy/dataset-ecg/main/ecg.dat -o ecg.dat
curl -fsSL --retry 2 https://raw.githubusercontent.com/Reference-LAPACK/lapack/dd5ca4f203c0f1c479ebf6b7d73f018f75843c7a/SRC/dlatbs.f -o dlatbs-master.f
sha256sum -c checksums.txt
