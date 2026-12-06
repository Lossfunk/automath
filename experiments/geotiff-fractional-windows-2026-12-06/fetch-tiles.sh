#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p tiles
for lat in 45 46 47; do
  for lon in 8 9 10; do
    k=$(printf 'Copernicus_DSM_COG_10_N%d_00_E%03d_00_DEM' "$lat" "$lon")
    curl -fLsS "https://copernicus-dem-30m.s3.eu-central-1.amazonaws.com/$k/$k.tif" -o "tiles/$k.tif"
  done
done
sha256sum -c tiles.sha256
