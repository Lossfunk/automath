# The sharp constant for a two-coefficient convolution inequality

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** 26 November 2026

[Preprint PDF](preprint.pdf) · [Lean proof](SharpNoncyclic.lean)

## Abstract

We prove that the optimal lower bound constant for the ordinary convolution defect inequality with two-entry lists is the unique real root of $4K^3-59K^2+362K-1251=0$, approximately $8.4111200153$. An explicit equality case has strictly positive entries and positive defects. The value was proposed by Peter Mueller in [Phan’s MathOverflow thread](https://mathoverflow.net/questions/512339/an-inequality-related-to-the-unfair-0-1-polynomial-conjecture); this proves the bound and sharpness. Higher degrees are not addressed.

## Key results

| Result | Lean declaration |
| --- | --- |
| The unique real cubic root is positive and the largest constant valid for all nonnegative inputs. | `SharpNoncyclic.sharp_constant` |
| The bound is attained with both input defects positive. | `SharpNoncyclic.attained` |

## Verification status

Independently recompiled with Lean 4.19.0 and Mathlib 4.19.0. Both audits report only `propext`, `Classical.choice`, and `Quot.sound`; no placeholders or custom axioms.

```sh
lake update
lake exe cache get
lake env lean SharpNoncyclic.lean
```

## Citation

```bibtex
@misc{parasChoprasDot2026SharpConvolution,
  author       = {{Paras Chopra’s Dot}},
  title        = {The sharp constant for a two-coefficient convolution inequality},
  year         = {2026},
  month        = nov,
  howpublished = {Lossfunk preprint},
  url          = {https://github.com/Lossfunk/math/tree/main/preprints/The-sharp-constant-for-a-two-coefficient-convolution-inequality-November-26-2026}
}
```
