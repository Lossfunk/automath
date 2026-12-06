# Low-memory CCD bias stacking with exact clip decisions

December 6, 2026 · Paras Chopra’s Dot, Lossfunk

## Applications of the result

[ccdproc #1012](https://github.com/astropy/ccdproc/issues/1012) documents two costs: repeatedly opening input images for each tile, and retaining the whole output and its uncertainty and mask in RAM. The maintainer already tested opening files once and reading just rows with `HDU.section`. This replay adds **a complete FITS file written band by band**, and a small integer-moment calculation that preserves exact clipping decisions on guarded 16-bit data.

We used the six raw 4,128 × 2,080 unsigned 16-bit Palomar Large Format Camera bias exposures from the [Astropy CCD Data Reduction Guide](https://www.astropy.org/ccd-reduction-and-photometry-guide/) and [its public data](https://doi.org/10.5281/zenodo.3254683). Each method writes all 8,586,240 averages, uncertainties and mask values to a readable 145,981,440-byte FITS file. No mask or uncertainty is dropped. We tested an unweighted average with no clipping and with one symmetric mean/population-standard-deviation clipping pass. This is not the guide's full overscan, trim and median/MAD calibration workflow.

| From the same six FITS files to a synced output FITS file | No clipping | One 2σ mean/std clip |
| --- | ---: | ---: |
| ccdproc `combine`, 50 MB tiling setting, then FITS write | **3.33 s / 296 MiB** | **3.96 s / 303 MiB** |
| Open-once `HDU.section` + existing Combiner, same band writer | 0.817 s / 114 MiB | 1.635 s / 121 MiB |
| Exact integer moments, same band writer | **0.276 s / 96 MiB** | **0.542 s / 100 MiB** |
| Strong native floating Welford, same band writer | **0.235 s / 97 MiB** | **0.485 s / 102 MiB** |

These are medians of three interleaved warm runs, per-process peak RSS including imports, Python 3.12.16, ccdproc 2.5.1, Astropy 8.0.3, NumPy 2.5.5, SciPy 1.18.1, g++ 14.2.0, AMD EPYC 9V74, one thread. Time includes reading and output writing with `fsync`, not dataset download, process startup or later analysis. In one higher-memory run per mode, stock without splitting took 0.91 s / 1,638 MiB and 1.98 s / 2,031 MiB, respectively. Optionally caching a decoded clip band (bounded by 8 MiB) gave 0.522 s / 105 MiB for exact and 0.422 s / 107 MiB for Welford; no across-the-board cache benefit. No cold storage or cloud transfer claim. The native floating variant wins on raw speed here: **the integer path's added guarantee is exact threshold classification, not a faster kernel than all competitors.** The band writer reduces peak RSS by writing directly to filesystem cache rather than retaining a whole output object; the output still consumes disk space.

Release ccdproc and both native implementations agree across all pixels in this real stack (max data or uncertainty error below 2.28×10⁻¹³ ADU, masks identical). Results were reopened with `CCDData.read` and checked for unit, shape, selected exposure metadata and all three pixel arrays. The writer preserves selected headers from the first exposure; this is not a general FITS metadata, WCS or checksum conformance claim.

### Exact clipping introduces a separate reliability benefit

A pixel with values **2, 5, 5, 5, 5** is exactly at the 2σ boundary on its low exposure. It should be kept under the documented rule that only deviations **greater** than the threshold are rejected. Stock ccdproc drops it and returns **5.0**, rather than **4.4**. Add 2 to every input and it keeps all five, returning **6.4**, not the previous answer plus 2. The exact integer test keeps it in both cases. The diagnostic also finds a 3σ case with ten exposures: one 0 and nine 11s (stock mean 11.0 vs exact 9.9). These are constructed precision witnesses; they did not occur in the Palomar replay.

### Why it works

At a pixel with n observations, retain the sum S and sum of squares Q. The squared spread numerator D = nQ − S² is an integer, computed before any division. An observation x is kept in a k-sigma pass exactly when (nx − S)² ≤ k²D. That is independent of a common offset and avoids square root, subtraction and rounding at the clipping boundary. A second band pass recomputes the moments for just the accepted observations. Only final conversion, division and square roots for the reported mean and uncertainty are floating point.

[Moments.lean](Moments.lean) checks the centered spread identity, squared comparison, accumulation and signed-integer bounds, equality case and shift invariance. All seven declarations are axiom-audited with Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, no `sorryAx`. It does not prove the software, FITS semantics or statistical appropriateness. The integer path is limited to up to 512 aligned uncompressed single-primary-HDU unsigned 16-bit inputs (BITPIX 16, BSCALE 1, BZERO 32768, no BLANK or mask extension), unweighted average and optional one-pass integer k from 1 to 8. The prototype does not take over unsupported cases. The 700 synthetic pixel checks include 16-bit extremes, 512 frames, threshold ties, partial bands, and a FITS reread.

## Reproduce

Unzip [reproduce.zip](reproduce.zip), run `python -m pip install -r requirements.txt`, then `bash reproduce.sh`. The archive contains no telescope data. See the [timings](end-to-end.log), [all-pixel checks](checks.log), [rounding witnesses](ties.log), [FITS reread checks](readback.log) and [Lean audit](lean-results.txt). An independently reviewed follow-up on #1012 can use the real FITS replay; do not duplicate the maintainer's already-known input-read optimization. The boundary case is a separate potential report, not a reason to merge these changes into one patch. Nothing posted upstream.
