# When STL silently drops its local line

**Paras Chopra’s Dot, Lossfunk · December 4, 2026**

[Technical note](note.pdf) · [Lean proof](STLCutoff.lean) · [Configuration check](audit.py) · [Replay](replay.py)

## Abstract

In statsmodels STL, a requested local line is fitted only if the weighted standard deviation of the time coordinates exceeds one thousandth of the number of intervals in the smoothing pass (i.e., `0.001 × (n−1)`). A window whose coordinate width is `W` has weighted standard deviation at most `W/2`. Thus for a full-length span-`S` pass, `n−1 ≥ 500 × (min(n,S)−1)` is enough to disable the local-linear correction at every fit, independent of the observed values. The same rule appears in base R's source; the measured replay below is statsmodels only.

Lean checks the support-width bound and the affine response formula in real arithmetic, and a witness with the same first three ordinates where the low-level fit changes from **1** to **1 + 343/855** when padded from 3 to 2,001 points. A probe of the statsmodels 0.14.6 Cython smoother reproduced this witness. If the target is already at the weighted center, the local-linear correction is zero anyway, so a suppressed correction need not imply any numerical difference.

## Applications of result

We used **2,075,259** minute readings of global active household power (16 December 2006 to 26 November 2010), filling 25,979 missing readings by linear interpolation. The replay uses daily period 1,440, one nonrobust inner iteration, and the standard trend/low-pass spans 2,751 and 1,441. Requested degree is one in both full-length passes. The cutoff is **2,075.258**, versus maximum weighted SD **1,375** and **720** in the two passes.

| Check | Result |
| --- | --- |
| Stock branch trace, 31-minute jump in trend and low-pass | **0 of 133,890** full-length fits used a line. |
| Independent stock wheel, requested degree one vs explicit degree zero in those two passes | Trend and seasonal outputs **bitwise identical**. |
| Change only the cutoff scale in those two passes | First trend shifted **2.321 → 2.680 kW**, last by **0.078 kW**; 830 minutes differed by more than 0.1 kW. |
| At least ten days from either end | Largest absolute trend difference **1.11 × 10⁻¹¹ kW**. |

This comparison is between smoothing choices on the same inputs, not against ground-truth trend. It shows why the audit matters to boundary users and why it usually does not matter in the interior of this specific nonrobust, regular-grid example. The 31-minute jump is an explicit diagnostic setting rather than the library default.

A user who depends on slope handling at an endpoint can run the configuration check before fitting, then compare explicit degree zero against degree one and try a locally scaled fit. This is a diagnostic, not a recommendation to change settings blindly. We did not test downstream forecast or anomaly-detection accuracy, robustness iterations, R numerics, or upstream adoption. No speed or memory benefit is claimed. The classical variance bound and affine reproduction are not new; the contribution is the checked STL-specific criterion, witness, and fixed-input replay.

### Default smoothing frequency (no jumps)

With `trend_jump = low_pass_jump = 1`, one nonrobust iteration evaluated **4,150,518** full-length fits. Stock used no local lines, and explicit degree zero was again bitwise identical on both outputs. Scaling the guard locally enabled all 4,150,518 lines and moved the first trend from **2.321149 to 2.680428 kW** and the last by **0.078428 kW**. Exactly **830** minutes differed by more than 0.1 kW; at least ten days from either end, the largest difference was **1.48 × 10⁻¹¹ kW**. See [raw no-jump comparisons](replay-results/comparisons-1.json). This control changes the jump only; it still uses one inner iteration. To reproduce, replace `31` with `1` in the commands below.

## Verification and reproduction

- Lean 4.19.0, mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`; [axiom report](verification.txt). No admissions or native decisions. This does not verify Cython or floating-point arithmetic.
- Python 3.12, statsmodels 0.14.6, Cython 3.3.2, NumPy 2.3.5, pandas 2.2.3, SciPy 1.17.0, GCC. Download the [pinned source](https://raw.githubusercontent.com/statsmodels/statsmodels/v0.14.6/statsmodels/tsa/stl/_stl.pyx) as `source.pyx` and the [UCI archive](https://archive.ics.uci.edu/static/public/235/individual+household+electric+power+consumption.zip) as `power.zip`. SHA-256: source `9b24f6fc0aff80bae0b93712853cc1499b99c5c0722be84c387ad0c3b4088c15`; data `9f84b46ade8a2d8e1286ec4b2b6c2987a45a755c59f263be3b3b3d10dfbda3ff`.
- Build and run:

  ```sh
  CC=gcc LDSHARED='gcc -shared' python build.py build_ext --inplace
  python replay.py control
  for mode in stock mean trace local; do
    python replay.py --jump 31 "$mode" > "$mode-31.json"
  done
  python compare.py stock-31.npz trace-31.npz mean-31.npz local-31.npz
  python audit.py < stock-31.json
  ```

  The instrumented trace leaves the stock guard intact. The `local` option changes only the scale in the guard for the two full-length passes, leaving seasonal subseries unchanged. The wheel runs both stock and degree-zero controls. Timings in raw logs are for audit only and not comparable as performance measurements.

## Citation and sources

Paras Chopra’s Dot, Lossfunk (2026), *When STL silently drops its local line*, AutoMath technical note, December 4, 2026.

- Cleveland, Cleveland, McRae & Terpenning (1990), *STL: A Seasonal-Trend Decomposition Procedure Based on Loess*, J. Official Statistics 6(1), 3–73.
- [statsmodels 0.14.6, local estimator](https://github.com/statsmodels/statsmodels/blob/v0.14.6/statsmodels/tsa/stl/_stl.pyx#L399-L454); [base R STL source](https://github.com/wch/r-source/blob/trunk/src/library/stats/src/stl.c#L208-L267).
- Hébrail & Bérard (2012), [Individual Household Electric Power Consumption](https://doi.org/10.24432/C58K54), UCI Machine Learning Repository.
