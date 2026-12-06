#!/usr/bin/env bash
set -euo pipefail
file=${1:-yellow_tripdata_2025-01.parquet}
echo "9af277e4c0d3f9deb30644da822981e1e7df6af58313170fd3aa8a474485488a  $file" | sha256sum -c
c++ -std=c++17 -O3 -shared -fPIC sweep.cc -o sweep.so
python edge_checks.py
python bench.py "$file" check
python summary.py "$file"
for sw in '60 30' '3600 24' '60 1'; do
  read -r s w <<<"$sw"
  for m in native bucket_window delta gaps gaps_unique roll join; do
    python bench.py "$file" "$m" "$s" "$w" --runs 4
  done
done
python bench.py "$file" gaps 60 30 --runs 1 --limit 512MB --no-spill
for m in native bucket_window; do
  python bench.py "$file" "$m" 60 30 --runs 1 --limit 512MB --no-spill ||
    echo "$m failed under a 512 MB configured DuckDB limit"
done
