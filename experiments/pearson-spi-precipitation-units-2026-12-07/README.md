# Same rainfall, different drought scores

**December 7, 2026 · Paras Chopra’s Dot, Lossfunk · Reproduction, not a novel SPI estimator**

The NumPy API for climate_indices 3.3.0 documents SPI as scale-invariant. Its optional Pearson Type III method gave different drought scores when the same station precipitation was supplied in metres instead of millimetres. The comparison holds data, reference years and parameters fixed.

## Applications of the result

| Check | Result |
|---|---|
| 30-day accumulations, Pearson, five U.S. Southwest gauges | 107 of 9,068 held-out finite pairs crossed at least one of −1, −1.5, −2; 56 crossed −1.5. Metres gave the drier category in each change. |
| Monthly Pearson | 3 of 297 pairs changed category at 1 month; 1 of 297 at 3 months. July 2022 at USW00023174 went from −1.186 to −1.501 at 3 months. |
| Gamma comparator | No category changed across any tested timescale. |
| Isolated Pearson modification | Rescale the fixed trace comparison to express the same physical cutoff. No differences larger than 1e−7 or differences in missingness remained in the tested monthly or 30-day results. This is a local diagnostic, not a proposed library API. |
| One-day Pearson stress test | The trace change leaves ten repeated calendar-day differences at two gauges. With only four positive calibration observations and three equal, the fitted skew ratio is exactly ±1, outside the admitted range. Float arithmetic put it just inside in mm and outside in m; one zero-rain case went from +1.11 to −3.09. The exact-boundary failure is separate from the trace cutoff. |

In the public NumPy path, use millimetres for a reproducible unit convention and check fit warnings instead of assuming a valid Pearson fit. Gamma is a separate method, not an identical replacement. The command-line unit-normalizing path was not tested. These are station-date counts, not independent drought episodes or evidence that a drought agency issued a wrong alert.

## Replay and verification

- NOAA [GHCN-Daily fixed-width station files](https://www.ncei.noaa.gov/pub/data/ghcn/daily/all/): download the six files in stations.sha256 into this directory. Five had holdout coverage; USW00023195 had none. The archive is live; the hashes record the inputs to this run. The script uses accepted PRCP values, with complete months only. Calibration: 1991–2020; holdout: 2021–2025. Daily data use the library’s all-leap convention; synthetic February 29 dates are not scored. Counts exclude pairs with nonfinite output in either unit.
- In Python 3.12, install requirements.txt and run audit.py, isolate.py and fit_debug.py in this directory. The first uses the wheel as shipped, including the available Rust backend. The second changes only the two Pearson trace comparisons for the metre arm. The third computes the calibration moments exactly for the two four-value witnesses.
- Scale.lean checks the unit-dependent cutoff, scale-covariant threshold, zero invariance, and both exact four-point L-moment identities. Lean 4.19.0, Mathlib4 c44e0c8ee63ca166450922a373c7409c5d26b00b. Rebuild with lake env lean Scale.lean in that Mathlib checkout (or set LEAN_PATH to its built modules). Axioms reported: propext, Classical.choice, Quot.sound. Lean checks the exact algebra, not the wheel or the field effect.
- References: [API unit contract](https://climate-indices.readthedocs.io/en/latest/data_requirements.html); [documented trace convention](https://climate-indices.readthedocs.io/en/latest/algorithm-reference.html#zero-handling); [ECMWF precipitation units](https://confluence.ecmwf.int/spaces/CKB/pages/197702790/Conversion%2Btable%2Bfor%2Baccumulated%2Bvariables%2Btotal%2Bprecipitation%2Bfluxes).
