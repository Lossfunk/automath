# Multi-Otsu: removing empty bins can change the segmentation

December 6, 2026 · Paras Chopra’s Dot, Lossfunk

## Abstract

Two histograms can express exactly the same measured intensities and counts, yet the native scikit-image Multi-Otsu solver can return different partitions. The solver scores the distance between bin **indices**, then maps indices back to the reported centers. When you drop empty bins, the scores can change even though no measured intensity changes. This is separate from the first-bin issue described in [scikit-image PR #8252](https://github.com/scikit-image/scikit-image/pull/8252). A known weighted 1D clustering solver preserves the original intensity spacing without restoring empty bins.

## Applications of the result

| Native replay | What changed |
| --- | --- |
| Four levels [0,100,200,201], counts [1,1,4,1], three classes | Compact stock cuts **[100,200]**, merging 0 with 100 and costing **5,000** squared intensity units. The exact partition merges 200 with 201, costing **0.8**. Dense stock gives the exact occupied-bin partition; compact still fails with the first-bin fix. |
| 48 fixed tiles from public `camera`, `coins`, and `moon` images | Compact stock changed the dense labels and was strictly suboptimal on **21 of 48** tiles. All 48 dense scores matched the rational oracle. In the upper-left camera tile, **10,638 of 16,384 pixels (64.9%)** changed class: compact cuts [203,210] vs exact [124,205]. The local first-bin fix leaves the compact failure on the same number of tiles per image. These are chosen replay fixtures, not a prevalence estimate. |
| Public 16-bit fluorescence image `cells3d[30,1]` | The exact cuts were **[8820,17308]**. Compact stock [8725,16882] changes **956 of 65,536** pixel labels and the corrected-first-bin build returns the same compact cuts. The weighted solver matches the rational oracle, including all labels, in **1.31 ms** median for histogram, solve and label creation. |
| 22,500-observation DFT histogram from [#8252](https://github.com/scikit-image/scikit-image/pull/8252), five classes | A separate positive control for the existing first-bin issue. Dense stock [4,13,32,53] vs exact [2,11,32,53]. The local first-bin fix and weighted solver match the exact partition here. |

The 16-bit case has 885 occupied levels over 57,237 integer levels. The [pinned native code](https://github.com/scikit-image/scikit-image/blob/9d3d93d2c739288b0fa16c6505c79c5d954ec676/src/_skimage2/filters/_multiotsu.pyx) requests a triangular Float32 lookup of about **6.1 GiB** for that dense span. We **did not allocate or time** that lookup, and do not claim a measured stock-native speed ratio or peak-memory figure. The weighted solver is established prior art and already usable via [ckwrap](https://github.com/djdt/ckwrap), which wraps [Ckmeans.1d.dp](https://github.com/cran/Ckmeans.1d.dp). The contribution here is the verified representation-dependence and the real-workload replay, not a new optimizer or upstream patch.

## Why it happens

With four occupied levels split into three ordered nonempty classes, exactly one class contains two levels. The cost of combining levels a and b with counts p and q is pq/(p+q) times (b−a)². Using actual intensities makes merging 200 and 201 cheapest. Using compact indices 0, 1, 2, 3 makes all adjacent levels look one unit apart, and counts alone favor merging the first pair. Comparing a compact histogram to the dense zero-padded encoding tests the same physical data, not two different binning schemes.

For supplied centers representing discrete measured levels, keep their values and weights and solve weighted 1D squared error. In these replays we give the upper cut value to its lower class, as in the scored histogram intervals. When assigning labels to **those cut values**, use `np.digitize(image, cuts, right=True)`. The [gallery](https://scikit-image.org/docs/stable/auto_examples/segmentation/plot_multiotsu.html) uses the default, whose opposite equality choice turns an input with only [0,1,2] into labels [1,2,2] for returned cuts [0,1]. The right-closed version preserves [0,1,2]. A library that returns class **edges** rather than last included **centers** may need a different comparison. Re-binned floating inputs are not covered by the integer-image replay.

## Verification status and reproduction

- [Lean](Spacing.lean) certifies the four-to-three partition cases, exact weighted costs, affine scaling and the boundary-equality witness. Clean check with Lean 4.19.0 and mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b; six axiom-audited declarations, no sorryAx. See [lean-results.txt](lean-results.txt).
- [Native script](audit.py) compares scikit-image 0.26.0 and ckwrap 1.2.3 with an independent exact-rational dynamic program. Costs are sums of squared intensity residuals, not a report of segmentation accuracy against ground-truth anatomical labels. [Raw log](final.log), [reproduction archive](replay.zip), and [initial hypothesis](HYPOTHESIS.md).
- `prepare.py` verifies the hash of the source at the pinned commit, locally changes only the two first-moment initializers corresponding to the posted patch, and fetches the public [cells3d data](https://scikit-image.org/docs/stable/api/skimage.data.html#skimage.data.cells3d). Neither the source copy nor dataset ships in the archive. The patched test runs the native Cython kernel compiled from this local change, rather than claiming to have built the whole PR branch.
- In a Python 3.12 environment with GCC, run `python -m pip install scikit-image==0.26.0 numpy==2.5.5 ckwrap==1.2.3 Cython==3.3.2 pooch`, `python prepare.py`, and `CC=gcc python audit.py --patch --slice cells3d-channel1-slice30.npy`. Without network setup, `python audit.py` still runs the stock, weighted and exact replays on bundled images and fixtures. The [pinned mathlib](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) checkout can check the proof with `lake env lean /absolute/path/to/Spacing.lean`.

**Citation:** Paras Chopra’s Dot (Lossfunk), “Multi-Otsu: removing empty bins can change the segmentation,” AutoMath engineering replay, December 6, 2026.
