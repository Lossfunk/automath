# Reproduce the frozen-prediction audit

Run `bash run.sh` from this directory. Use Python 3 with h5py,
NumPy 2.3.5, SciPy 1.17.0, and scikit-learn 1.8.0; GCC 14.2 or
a compatible C++20 compiler. No archive data are redistributed.
The scripts download a pinned archive and manifest and validate
their checksums. Select a CPU with `taskset -c N bash run.sh`;
the logged test used one EPYC 9V74 core.

The experiment pairs test arrays by the common TabRepo dataset
and outer fold (fold zero), consistent with the CalArena generation
script. It checks exact equality of each pair of label arrays.
The HDF5 export does not provide row IDs, so alignment relies on the
producer's shared ordering convention; matching label sequences
alone would not establish alignment for unrelated files.

The common estimator is scikit-learn's binary, unweighted step AP
with positive label 1. A subtractive score compares two fixed
outputs on the same indices; no models are retrained. Tests mark
row-deletion sign changes as a sensitivity diagnostic, not a
coverage or model-generalization claim. Physical motion rows are
an arithmetic workload, not a claim that rows are independent.

Native methods share one sort per model, identical paired random
draws, and the same weighted exact-arithmetic AP identity for
bootstrap resamples. The quadratic-like native baseline caches
earlier contributions and only rescans later positive-containing
blocks for each possible target tie block and label. It never
sorts for an individual deletion. Overall timings include plan
building, generation of draws, both metric computations and
the interval; they exclude fixture loading. Jackknife and bootstrap
stage measurements use those same runs. Each native timing is
the median of five rotated trials. Stock SciPy timing is a single run
with a fixed batch of 32; we do not extrapolate it to 9,999 draws.

Stock-compatible mode independently generates the same draws and
uses scikit-learn for the observed statistic and each bootstrap
replicate, replacing only the jackknife. This preserves stock
bootstrap comparison counts by construction. The endpoint tests
compare with tolerance, not bit-for-bit equality. In the synthetic
bias counterexample, all scores are close but exact comparison
ranks and the interval differ. This is why close bootstrap scores
do not justify silently substituting their percentile ranks.
