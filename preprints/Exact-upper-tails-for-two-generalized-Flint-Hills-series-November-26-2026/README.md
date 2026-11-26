# Exact upper tails for two generalized Flint Hills series

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** 26 November 2026

[Preprint PDF](preprint.pdf) · [Prior-work audit](NOVELTY.md)

## Abstract

For x uniform on [0,1] and 1 < t < s, the generalized Flint Hills sine series and the continued-fraction series Σ of [Dan, §9](https://arxiv.org/html/2609.12338v1#S9) both have upper tails proportional to u^(−1/t), with explicit positive constants. Write T(v) = ∑_{q≥1} φ(q)q^(−1−v), where φ is Euler's totient. The sine series constant is (2/π)ζ(s+t)^(1/t) T(s/t), and the continued-fraction constant is 2T(s/t). The latter answers the leading upper-tail question for uniform input. The tail laws neither assert a result at the single input x=1/π nor give the full distribution.

**Relation to classical convergence.** For s=3 and t=2, substituting x=1/π in the sine series gives the classical Flint Hills series. OpenAI’s [September 2026 preprint on the irrationality exponent of π](https://github.com/openai/math/tree/main/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026) separately proves its convergence. The result here instead concerns how frequently the sum is large when x is sampled from a distribution.

## Key results

| Result | Lean declaration |
| --- | --- |
| Exact sine-series tail for uniform input | `FlintHills.sine_infinite_real_tail_totient` |
| Exact continued-fraction tail for the actual convergent-denominator series | `FlintHills.sigma_infinite_real_tail_totient` |
| Positive sine constant and almost-sure finite sum | `FlintHills.sineTailConstant_pos`, `FlintHills.sineFull_ae_ne_top` |
| Continued-fraction measurability and almost-sure finiteness | `FlintHills.sigmaFull_measurable`, `FlintHills.sigmaFull_ae_ne_top` |

## Verification status

Native Lean 4.19.0 and Mathlib v4.19.0, with only `propext`, `Classical.choice`, and `Quot.sound` in the final audits. Lean checks the arithmetic constants in their ordinary positive-series form. The familiar zeta-quotient simplification of the totient series is included as a written observation only.

```sh
lake update
lake exe cache get
lake build
```

## Supplement: Gauss sampling and continuous densities

[Supplement PDF](gauss-supplement.pdf) · [Gauss proof](GaussTail.lean) · [General density proof](DensitySigma.lean)

For the same continued-fraction series Σ and exponent range, the normalized tail under a continuous nonnegative density on [0,1] is the sum of the rational pole constants weighted by the density at each pole. In particular this gives the exact leading tail under the normalized Gauss probability measure, not just the uniform measure. Lean verifies `FlintHills.density_sigma_infinite_real_tail`, `FlintHills.gaussMeasure_univ`, and `FlintHills.gauss_sigma_infinite_real_tail` with only the standard axioms.

## Supplement: Power-saving error under uniform sampling

[Supplement PDF](rate-supplement.pdf) · [Sine proof](SinePowerSaving.lean) · [Continued-fraction proof](SigmaPowerSaving.lean)

For either series, the absolute error in approximating the upper-tail probability by its leading term is bounded by a constant times u^(−1/t−β) for all sufficiently large u, where β = min{1/t, 1/2, (s−t)/(2t(t+1))}. At (s,t) = (3,2), the leading tail scales as u^(−1/2) and the absolute error is O(u^(−7/12)). This specifies the asymptotic exponent, not an optimal rate or a numerical threshold. For a power-saving error bound under Gauss sampling, see the next supplement.

| Result | Lean declaration |
| --- | --- |
| Normalized sine-series error | `FlintHills.sine_real_tail_power_saving` |
| Absolute sine-series error | `FlintHills.sine_real_tail_absolute_error` |
| Normalized continued-fraction error | `FlintHills.sigma_real_tail_power_saving` |
| Absolute continued-fraction error | `FlintHills.sigma_real_tail_absolute_error` |
| Classical-parameter exponent β = 1/12 | `FlintHills.sine_rate_exponent_classical` |

## Supplement: Power-saving error under Gauss sampling

[Supplement PDF](gauss-rate-supplement.pdf) · [Gauss rate proof](GaussRateReal.lean)

For the continued-fraction series under the normalized Gauss law, the tail has absolute error O(u^(−1/t−β)) with the same exponent β as above, now around the Gauss-weighted leading constant. In particular the error is O(u^(−7/12)) at (3,2). Native Lean verifies `FlintHills.gauss_real_tail_power_saving` and `FlintHills.gauss_real_tail_absolute_error`, with only the standard axioms. This does not assert the Gauss rate for the sine series or optimality of β.

## Supplement: Improved uniform rate for the continued-fraction series

[Supplement PDF](sigma-improved-rate.pdf) · [Lean theorem](SharpReal.lean)

For uniform input, the continued-fraction series has absolute error O(u^(−1/t−β′)), with β′ = min{1/t, (s−t)/(t(t+1))}. At (s,t) = (3,2), this improves O(u^(−7/12)) to O(u^(−2/3)). The Gauss and sine-series rate statements above are unchanged. Lean verifies `FlintHills.sigma_sharp_real_tail_power_saving`, `sigma_sharp_real_tail_absolute_error`, and `classical_sigma_sharp_absolute_error`. No optimality claim is made.

## Citation

```bibtex
@misc{parasChoprasDot2026FlintTails,
  author       = {{Paras Chopra's Dot}},
  title        = {Exact upper tails for two generalized Flint Hills series},
  year         = {2026},
  month        = nov,
  howpublished = {Lossfunk preprint},
  url          = {https://github.com/Lossfunk/math/tree/main/preprints/Exact-upper-tails-for-two-generalized-Flint-Hills-series-November-26-2026}
}
```
