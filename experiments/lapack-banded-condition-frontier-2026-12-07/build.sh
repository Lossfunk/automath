#!/bin/sh
set -eu
cd "$(dirname "$0")"
python patch.py
python build.py
: "${GF:=gfortran}"
: "${OPENBLAS:?Set OPENBLAS to the absolute path of the SciPy LP64 shared library}"
for name in dlatbs dpbcon dtbcon; do
    for kind in stock patched; do
      # Optional FFLAGS supports locating the frontend in a portable compiler tree.
      "$GF" ${FFLAGS:-} -O3 -fPIC -ffixed-line-length-none -c "$name-$kind.f"
    done
done
gcc -shared -o "${PAIR_OUTPUT:-paired.so}" dlatbs-*.o dpbcon-*.o dtbcon-*.o "$OPENBLAS" \
    -Wl,-rpath,"$(dirname "$OPENBLAS")" -l:libgfortran.so.5
