#!/usr/bin/env bash
set -euo pipefail
for f in Midi-Piano Karajan1946; do
  curl -fLsS "https://www.audiolabs-erlangen.de/resources/MIR/FMP/data/C3/FMP_C3S3_Beethoven_Fifth-MM1-21_${f}.wav" -o "$f.wav"
done
python fetch_swd.py
sha256sum --check data.sha256
