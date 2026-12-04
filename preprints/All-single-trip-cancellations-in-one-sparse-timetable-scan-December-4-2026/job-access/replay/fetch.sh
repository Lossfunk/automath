#!/usr/bin/env bash
set -euo pipefail
curl --retry 2 -fsSL --max-time 480 https://download.geofabrik.de/north-america/us/massachusetts-261201.osm.pbf -o ma.osm.pbf
curl -fsSL --max-time 150 https://www2.census.gov/geo/tiger/TIGER2024/TABBLOCK20/tl_2024_25_tabblock20.zip -o blocks.zip
curl -fsSL --max-time 70 https://lehd.ces.census.gov/data/lodes/LODES8/ma/wac/ma_wac_S000_JT00_2024.csv.gz -o jobs.csv.gz
curl -fsSL --max-time 100 https://cdn.mbtace.com/archive/20261124.zip -o mbta.zip
sha256sum -c SHA256SUMS
