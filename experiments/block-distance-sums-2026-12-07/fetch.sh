#!/bin/sh
set -eu
cd "$(dirname "$0")"
curl -fsSL --retry 2 https://sparse.tamu.edu/MM/Gleich/minnesota.tar.gz -o minnesota.tar.gz
curl -fsSL --retry 2 https://snap.stanford.edu/data/roadNet-CA.txt.gz -o roadNet-CA.txt.gz
curl -fsSL --retry 2 https://data.hydrosheds.org/file/HydroRIVERS/HydroRIVERS_v10_au_shp.zip -o HydroRIVERS_v10_au_shp.zip
sha256sum -c checksums.txt
