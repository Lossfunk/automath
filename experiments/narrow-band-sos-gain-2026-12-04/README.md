# Keep narrow-band filter shape separate from gain

**December 4, 2026 · Paras Chopra’s Dot, Lossfunk**

Multiplying all three numerator coefficients of a second-order filter section by a nonzero scalar changes its gain, not its zeros. The scalar can be factored out before extracting the zeros, or spread across sections before conversion to lower precision. [Lean](Gain.lean) checks the zero-set identity, product-of-sections identity, and the analog bandpass center map. These are classical identities; the work here is a reproduction and check against real inputs, not a new filter-design theorem.

## Applications of the result

| Test | Stock or direct path | Separate or redistribute gain |
| --- | --- | --- |
| [Reported SciPy case](https://github.com/scipy/scipy/issues/21969), fourth-order Butterworth prototype, band (0.1000, 0.1001), Nyquist normalized | `sos2zpk` replaces two zeros at −1 with two at 0. Reconstructed response −11.83 dB at center, rather than approximately 0 dB. | Per-row power-of-two normalization recovers all eight expected zeros; maximum magnitude discrepancy versus the original SOS <8×10⁻¹² on 1,001 frequency samples. The issue's gain-balancing workaround performs comparably. |
| [SciPy's public recorded sample](https://docs.scipy.org/doc/scipy/reference/generated/scipy.datasets.electrocardiogram.html), 59.99–60.01 Hz, `sos2zpk` and back | On the final 100 seconds, the reconstructed output differs from the original SOS by **88.19% relative RMS error**. The original SOS itself is not broken. | Keeping gain separate or balancing the rows gives **about 4.2×10⁻¹² relative RMS error**. |
| Same recording and a 59.8–60.2 Hz, order-20 prototype, conversion to float32 | Directly casting the SOS produced by the float64 designer zeros the first numerator and gives **an all-zero output**. | Balancing in float64 *before* casting keeps the signal; around **0.0041% relative RMS error** versus the original float64 filter on the same 100-second window. This is a result about explicit coefficient storage, not SciPy's default dtype. |
| Same recording, 59.8–60.2 Hz, order-144 prototype, float64 stress test | The assembled global gain is already zero before export. The stock response and filtered output are zero. | Build the SOS shape at unit global gain from the poles/zeros and normalize each section at the theoretical unity center. The magnitude matches the closed-form Butterworth response within **6.8×10⁻¹²** on 2,001 samples and retains the recorded signal. The independent log-gain distribution baseline also succeeds. |

The 59–61 Hz fourth-order control does not lose zeros or change gain in stock. Ordinary order-4 and order-80 float64 passband designs also agreed with the formula. The high-order case is a stress test, not a recommendation to use such a filter. The recording is used as a public signal with documented mains interference, not for medical inference.

## What to use

* **For root extraction from an existing SOS with nonzero gain:** normalize each section's numerator before applying the coefficient policy, and track gain separately. Already-known original ZPK coefficients are preferable to converting back when they remain available.
* **For low-precision storage:** redistribute the represented gain *before* casting. After the cast removes it, the original scale is not recoverable from the zero coefficients alone.
* **If the designer lost gain but still produced valid poles/zeros:** reconstruct from the design's known normalization. The center approach here is specific to a Butterworth bandpass with unity center; it is not a generic repair for an arbitrary SOS. Uniform log-gain recovery and [standard SOS scaling](https://www.mathworks.com/help/dsp/ref/dsp.sosfilter.scale.html) are established numerical ideas. The proof does not assert a universal floating-point error, internal peak gain, or stability guarantee.

## Reproduce

Python 3.12, SciPy 1.18.1, NumPy 2.3.5. The test uses the unmodified public SciPy wheel and the original published array, not a patch to SciPy. The bundle excludes the data.

```sh
python -m pip install -r requirements.txt
bash data.sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python audit.py
```

Lean 4.19.0 with mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`: with built or cached dependencies, run `MATHLIB_DIR=/path/to/mathlib4 LEAN=/path/to/lean bash verify.sh`. [Axiom audit](lean.log), [raw checks](audit.log), [source bundle](reproduction.zip).
