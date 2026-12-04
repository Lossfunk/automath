# Reproduce the Beijing replay

Use Python 3.12 with NumPy 2.3.5, SciPy 1.17.0, pandas 2.2.3, threadpoolctl 3.6.0, and a C++17 compiler. Download and checksum the public UCI archive; no records are bundled.

```sh
curl -fL https://archive.ics.uci.edu/ml/machine-learning-databases/00501/PRSA2017_Data_20130301-20170228.zip -o uci.zip
echo 'd1b9261c54132f04c374f762f1e5e512af19f95c95fd6bfa1e8ac7e927e3b0b8  uci.zip' | sha256sum -c -
g++ -O3 -march=native -std=c++17 -shared -fPIC exact.cpp -o exact.so
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 python replay.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 python audit.py
```

Use an allowed core in place of 0. The first script rotates four methods across seven repetitions and checks exact equality of each edge and its integer moments before recording timings. Each run starts with the in-memory raw 72-column array; loading and parsing are not timed. The second script independently checks all 2,556 pair coefficients against SciPy and checks one explicit synthetic cutoff counterexample. The first experiment, before overlap projection and before allowing the control to omit full-rank scattering, is in `first-replay.py` and `first-benchmark.json`; run that script instead of `replay.py` with the same setup. The stronger final comparison is in `projected.json`.

Double-precision BLAS is only used for bounded integer sums of products; the input range here keeps every product and sum of absolute products below 2^53. Subsequent threshold arithmetic uses integer square-root bounds and a strict exclusion comparison. Integer norms used in the exact scan must fit in signed 64-bit. The cutoff is 4/5, and a pair with zero variance is undefined and not included.
