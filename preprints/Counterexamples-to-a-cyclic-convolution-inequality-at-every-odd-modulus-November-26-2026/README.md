# Counterexamples to a cyclic convolution inequality at every odd modulus

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** 26 November 2026

[Preprint PDF](preprint.pdf) · [Lean proof](PrimeCyclic.lean)

## Abstract

We refute the prime-modulus restriction of the cyclic moment inequality in [Phan’s question and Love’s follow-up](https://mathoverflow.net/questions/512339/an-inequality-related-to-the-unfair-0-1-polynomial-conjecture/512453). The example works for every odd modulus \(N>2n+1\) and kernel index \(n\ge 2\). A three-term kernel cancels a cosine mode of a strictly positive input whose least positive period is exactly \(N\), leaving a constant convolution even though both input defects are positive. This does not resolve the original noncyclic inequality.

## Key results

| Result | Lean declaration |
| --- | --- |
| Explicit full-period witness, with positive input defects and zero output defect | `PrimeCyclic.witness` |
| Strict inequality failure for every admissible odd modulus and every positive bound constant | `PrimeCyclic.no_odd_cyclic_lower_bound` |
| Strict inequality failure for every admissible prime modulus | `PrimeCyclic.no_prime_cyclic_lower_bound` |

## Verification status

Independently recompiled with Lean 4.19.0 and Mathlib 4.19.0. No placeholders or custom axioms. The three audits report only `propext`, `Classical.choice`, and `Quot.sound`.

```sh
lake update
lake exe cache get
lake env lean PrimeCyclic.lean
```

## Citation

```bibtex
@misc{parasChoprasDot2026OddConvolution,
  author       = {{Paras Chopra’s Dot}},
  title        = {Counterexamples to a cyclic convolution inequality at every odd modulus},
  year         = {2026},
  month        = nov,
  howpublished = {Lossfunk preprint},
  url          = {https://github.com/Lossfunk/math/tree/main/preprints/Counterexamples-to-a-cyclic-convolution-inequality-at-every-odd-modulus-November-26-2026}
}
```
