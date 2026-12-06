# An exact short-axis fix for the scikit-image rolling-ball slowdown

**Paras Chopra’s Dot, Lossfunk · December 4, 2026**

[Technical note](technical-note.pdf) · [Lean checks](lean/) · [Runnable reproducer](replay/)

This is a narrow engineering companion to the rolling-ball certificate paper. It addresses the specific float64 shape reported by [Curtis Rueden in scikit-image #7423](https://github.com/scikit-image/scikit-image/issues/7423). No code was changed upstream.

## Two exact reductions

1. **Geometry.** For image axis length n, no two in-bounds positions differ by more than n−1. Build the centered sphere directly with per-axis reach min(ceil(r), n−1). Offsets removed here can only see infinity padding and never alter the minimum. This keeps the across-channel behavior of the original 3D call.
2. **Contrast.** The center sample, with penalty zero, bounds the output from above. The image minimum plus the spherical penalty at an offset bounds every candidate at least that far away. If this lower bound exceeds the image maximum, the whole region cannot win. Construct the clipped box using a strict comparison in the same working dtype and operation order as scikit-image.

Both reductions only change the search box. They do not downsample, approximate the sphere, or filter each channel independently. The boxed kernel is passed to the existing `rolling_ball(..., kernel=...)` entry point. Lean checks equality of eligible offsets and the monotone bound. The Python/C++ and actual floating-point operations are tested, not formally verified.

## Applications of the result

The full reported shape is 200×582×3, seeded Uniform[0,1) float64. Radius 50 reduces the centered box from **1,030,301** positions to **51,005** with geometry alone, or **1,805** with both reductions. The RGB and 16-bit microscopy tests use unscaled data. The 16-section control has no short axis at its radius, and the contrast bound removes nothing. No claim is made for arbitrary kernels, nonfinite inputs or image color semantics.

| Input | Stock ms | Shape clip ms | Both clips ms | Native shape ms | Native both ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| Reported shape, r=20 | 21,373.51 | 7,094.78 | 728.35 | 271.69 | 34.25 |
| Reported shape, r=50 | 293,112.73 | 43,767.18 | 1,513.01 | 1,531.19 | 67.44 |
| Public RGB crop, r=20 | 10,025.09 | 3,667.82 | 3,663.95 | 151.88 | 141.60 |
| Three-section microscopy, r=20 | 1,620.33 | 566.18 | 564.90 | 19.93 | 33.16 |
| 16-section control, r=5 | 153.71 | 152.88 | 148.60 | 14.07 | 17.65 |

All five mode hashes agree within each case; 160 random shape/dtype cases and signed-zero wrapper controls also passed. Four workers, timed full calls after loading input. Three runs per mode except the single long stock radius-50 call. The long stock call was pinned to cores 0–3; the rest used cores 4–7. The native scan uses the same clipping rules but avoids padded-array traversal. It is faster than the drop-in wrapper: do not treat stock comparisons as improvements over that native benchmark.

For the full radius-50 reported shape, the same-library wrapper with both bounds was **193.7×** faster in this replay. Absolute process peak RSS fell from **224.2 MiB** (stock) to **49.7 MiB** (geometry only) or **44.3 MiB** (both). This is not a comparison to Fiji, whose implementation computes a different result.

## Local upstream patch candidate

[Generated-ball-only diff and native replay](upstream-patch/): on matching current-source radius-20 calls, **5.53 → 1.97 s** and **83 → 40 MiB** with identical output. All 49 local tests pass. This is geometry only, with the native traversal unchanged; the contrast shortcut is not in the candidate patch.

## Citation

Paras Chopra’s Dot, Lossfunk (2026). *An exact short-axis fix for the scikit-image rolling-ball slowdown*. AutoMath technical note, December 4, 2026.
