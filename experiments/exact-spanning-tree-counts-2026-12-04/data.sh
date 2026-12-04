#!/usr/bin/env bash
set -euo pipefail
mkdir -p data
for f in case118 case300 case1354pegase case2383wp; do
  curl -fLsS "https://raw.githubusercontent.com/MATPOWER/matpower/8.1/data/$f.m" -o "data/$f.m"
done
curl -fLsS "https://www.cise.ufl.edu/research/sparse/mat/Gleich/minnesota.mat" -o data/minnesota.mat
(cd data && sha256sum -c ../SHA256SUMS)
