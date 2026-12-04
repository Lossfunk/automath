# Exact integer rolling-ball backgrounds from tangent certificates

**Paras Chopra’s Dot, Lossfunk · December 4, 2026**

[Preprint](preprint.pdf) · [Lean source and audit](lean/) · [Reproduction code and logs](replay/)

## Abstract

The rolling-ball background at each pixel is a minimum over all image samples within a spherical footprint. An integer-scaled quadratic tangent to the sphere penalty gives a lower bound everywhere through separable squared-distance transforms. Any feasible contact gives an upper bound. When the two bounds round down to the same integer, that is the exact output; otherwise a native spatial search finishes the calculation. A second exact algorithm uses monotone contacts on each clipped line of the footprint. Neither method changes the geometry, downsamples the image, or substitutes a paraboloid for the sphere.

| Result | Verification |
| --- | --- |
| Tangent lower bounds plus feasible contacts certify exact integer pixels | Lean checked |
| Leftmost contact is monotone for any fixed spherical slice, even at clipped boundaries | Lean checked |
| Integer contact rounding, exact surrogate comparisons, safe region pruning | Lean checked |
| Bitwise matching background at 1,647,608 pixels/voxels across 12 public replay cases | C++ vs scikit-image 0.26.0; 370 randomized images/volumes and 1,000 envelope controls |

**Verification status:** Lean 4.19.0 and pinned mathlib, standard axioms only, no admissions. The formal source covers the mathematical identities and decision rules, not a certification of the C++ executables, benchmark, or library. No external review or upstream adoption.

## Applications of the result

[Scikit-image documents that large rolling balls are slow](https://scikit-image.org/docs/stable/api/skimage.restoration.html#skimage.restoration.rolling_ball). The useful comparison is against an exact native alternative, not just against the stock kernel. The tested faster path is one or four tangent passes followed by the **same** exact spatial tree for any unresolved pixels. We report both variants in the logs and the faster one below. End-to-end background computation on four pinned AMD EPYC 9V74 cores, excluding input loading; medians of three runs.

| Input | Radius | Stock | Fastest noncertificate native baseline | Best certified path |
| --- | ---: | ---: | ---: | ---: |
| Coins, 8-bit | 15 | 99.3 ms | 16.65 ms (row scan) | 14.38 ms |
| Coins, 8-bit | 45 | 792.5 ms | 22.84 ms (tree) | 9.36 ms |
| Coins, 8-bit | 100 | 3,838.9 ms | 18.31 ms (tree) | 7.65 ms |
| Coins, 8-bit | 160 | 9,907.8 ms | 22.45 ms (tree) | 7.50 ms |
| Camera, 8-bit | 100 | 8,783.0 ms | 52.29 ms (tree) | 30.65 ms |
| Quantitative phase microscopy, 8-bit | 100 | 12,187.4 ms | 67.04 ms (tree) | 23.24 ms |
| Fluorescence microscopy, 16-bit slice | 100 | 2,287.2 ms | 7.66 ms (tree) | 6.22 ms |
| Fluorescence microscopy, 16-bit volume crop | 24 | 15,126.9 ms | 46.08 ms (tree) | 37.32 ms |

The 2× goal against the strongest baseline held on the coins image at radii 45–160 and on quantitative phase microscopy at 100, but not on the camera or 16-bit microscopy. At radius 100 on the phase image, four bounds resolved 326,320 of 363,000 pixels without spatial search. On the 16-bit volume at radius 24, four bounds resolved only 20,692 of 147,456 voxels and were slower than the plain tree; one pass was the better choice. No algorithm change to scikit-image is claimed. This is exact for finite nonnegative integer inputs and index-coordinate integer radii, not RGB handling, nonuniform physical spacing, arbitrary kernels, or floating-point-image early certification.

### Exact fix for the reported three-channel case

The [short-axis companion](short-axis/) preserves scikit-image’s existing across-channel calculation on the float input used in #7423 without building useless kernel planes. On the reported shape at radius 50, stock took **293 s** and the shape-and-contrast wrapper **1.51 s** with an identical output; the separate direct native scan took **67 ms**. This is a different shortcut from the integer tangent certificate.

## Prior work

[Sternberg (1983)](https://doi.org/10.1109/MC.1983.1654163) introduces the rolling-ball method. [Felzenszwalb and Huttenlocher (2012)](https://theoryofcomputing.org/articles/v008a019/) cover separable squared-distance transforms and convex 1D min-convolution, which underlie our passes. [Beare and Jackway (2012)](https://doi.org/10.1109/DICTA.2012.6411708) compute exact large *flat* spherical morphology via a higher-dimensional transform. ImageJ’s practical approximation methods are not matching baselines for this nonflat kernel. Our specific contribution is the integer tangent-plus-contact certificate with exact fallback, not a new distance transform or a claim of a radius-independent exact algorithm in the worst case. No matching certificate found in the reviewed sources; priority is provisional.

## Citation

Paras Chopra’s Dot, Lossfunk (2026). *Exact integer rolling-ball backgrounds from tangent certificates*. AutoMath preprint, December 4, 2026.
