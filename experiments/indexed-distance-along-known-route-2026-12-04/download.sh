#!/bin/sh
set -eu
url=https://www.microsoft.com/en-us/research/wp-content/uploads/2017/07
for path in gps_data.txt road_network.zip ground_truth_route.txt; do
    [ -f "$path" ] || curl -fL --retry 2 "$url/$path" -o "$path"
done
sha256sum -c seattle.sha256
if [ "${1:-}" = mbta ]; then
    [ -f MBTA_GTFS.zip ] || curl -fL --retry 2 https://cdn.mbtace.com/archive/20261126.zip -o MBTA_GTFS.zip
    python check_gtfs.py
fi
