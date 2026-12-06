#!/usr/bin/env bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
if [ ! -f lfc.tar.bz2 ]; then
  curl -fLsS 'https://zenodo.org/records/3254683/files/example-cryo-LFC.tar.bz2?download=1' -o lfc.tar.bz2
fi
echo '373cfadcbfa4172516c146c8d07b0485e77f73a7af02712d71fc775e33fce659  lfc.tar.bz2' | sha256sum -c
if [ ! -e example-cryo-LFC/ccd.006.0.fits ]; then
  python - <<'PY'
import tarfile
with tarfile.open('lfc.tar.bz2','r:bz2') as f:
    for m in f:
     if m.name.startswith('example-cryo-LFC/') and m.name.split('/')[-1].startswith('ccd.') and m.name.endswith('.fits') and m.name.count('/')==1:
        f.extract(m,filter='data')
PY
fi
c++ -O3 -std=c++17 -fPIC -shared moment.cc -o moment.so
python edge_cases.py
python ties.py
python verify.py example-cryo-LFC
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for k in 0 2; do
 for rep in 0 1 2; do
  if [ "$rep" = 1 ]; then methods='stock bands cpp_welford exact'; else methods='exact cpp_welford bands stock'; fi
  for m in $methods; do
   python finish_fits.py example-cryo-LFC "$m" --rows 64 --sigma "$k" --out "$out/$m.fit"
  done
 done
 for m in exact cpp_welford bands; do python read_back.py "$out/stock.fit" "$out/$m.fit"; done
done
