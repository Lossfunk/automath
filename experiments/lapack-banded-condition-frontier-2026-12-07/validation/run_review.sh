#!/bin/sh
set -eu
cd "$(dirname "$0")"
here="$PWD"
: "${GF:=gfortran}"
: "${WHEEL:?Give the recorded SciPy nightly wheel path; its SHA-256 is checked}"
assert_hash() { printf '%s  %s\n' "$1" "$2" | sha256sum -c -; }
assert_hash c41914cfdfa87138b045c732a990ca0d2aebd12e814f8101d766d8e49181a0ca "$WHEEL"
python -m pip install --no-deps --target nightly "$WHEEL"
commit=819afffd81d3c1a7355c3ddf043e1f53e597c88c
lapack=dd5ca4f203c0f1c479ebf6b7d73f018f75843c7a
curl -fsSL --retry 2 "https://raw.githubusercontent.com/scipy/scipy/$commit/scipy/interpolate/_bsplines.py" -o bsplines.current.py
curl -fsSL --retry 2 "https://raw.githubusercontent.com/Reference-LAPACK/lapack/$lapack/SRC/dlatbs.f" -o dlatbs-master.f
curl -fsSL --retry 2 https://raw.githubusercontent.com/scipy/dataset-ecg/main/ecg.dat -o ecg.dat
assert_hash 51c482a869722c5b7e63fb0c28d533598abfa2f2bd444fe78731df3b56596e4b bsplines.current.py
assert_hash b9e5e75fb8bf7cf77bb0b2263749223e6893da5f5be983120bff192d2325cdc0 dlatbs-master.f
assert_hash f20ad3365fb9b7f845d0e5c48b6fe67081377ee466c3a220b7f69f35c8958baf ecg.dat
cp bsplines.current.py nightly/scipy/interpolate/_bsplines.py
python patch.py dlatbs-master.f dlatbs-master-patched.f
python preload.py
ob=$(realpath nightly/scipy.libs/libscipy_openblas*.so)
"$GF" -O3 -fPIC -c bench_xerbla.f90 -o bench_xerbla.o
for v in stock guarded instrumented; do
  "$GF" -O3 -fPIC -ffixed-line-length-none -c preload-"$v".f -o preload-"$v".o
  "$GF" -shared -o preload-"$v".so preload-"$v".o bench_xerbla.o "$ob" -Wl,-rpath,"$(dirname "$ob")"
done
"$GF" fixture.f90 -o fixture preload-instrumented.so -Wl,-rpath,"$here"
LD_LIBRARY_PATH="$(dirname "$ob"):$here${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}" ./fixture
export PYTHONPATH="$here/nightly${PYTHONPATH:+:$PYTHONPATH}"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
env -u LD_PRELOAD python -u spline_replay.py wheel > spline-wheel.jsonl
for v in stock guarded; do
    LD_PRELOAD="$here/preload-$v.so" python -u spline_replay.py "$v" > spline-"$v".jsonl
done
python compare.py
LD_PRELOAD="$here/preload-guarded.so" python -u fpcheck_replay.py
lean SortedGate.lean
