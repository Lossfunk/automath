# A continued-fraction criterion for a harmonic sine sum

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** 26 November 2026

[Preprint PDF](preprint.pdf) · [Lean proof](HarmonicSine.lean)

## Abstract

We give an exact criterion for pointwise convergence of the centered harmonic sine sums
$F_N(x) = \sum_{k=1}^N (|\sin(\pi kx)|-2/\pi)/k$.
For irrational $x$, letting $q_j$ be its regular continued-fraction convergent denominators, the limit is finite exactly when $\sum_{j\ge 0} \log(q_{j+1})/q_j^2$ converges. An absolutely convergent log-sine series gives the limit; otherwise, and for rational inputs, the sums tend to minus infinity. This answers the continued-fraction question for centered pointwise asymptotics in [Cheng, Mishne and Steinerberger, §1.2](https://arxiv.org/html/1706.01362), not their separate local-maxima question.

## Key results

| Result | Statement | Lean declaration |
| --- | --- | --- |
| Irrational inputs | A finite limit exists exactly when the continued-fraction series converges. If the criterion fails, the sums tend to minus infinity. | `HarmonicSine.full_convergence` |
| Exact finite limit | The limit is the log-sine series in equation (2) of the preprint, which converges absolutely. | `HarmonicSine.full_convergence`, `HarmonicSine.logarithmicLimit_absolute` |
| Rational inputs | The centered sums tend to minus infinity at every rational input. | `HarmonicSine.centered_rat_atBot` |
| Examples | Both limit behaviors occur at Liouville inputs; finite irrationality exponent suffices for convergence. | Written proofs in the preprint; not separately formalized. |

## Verification status

The main theorem was kernel-checked with **Lean 4.19.0 and Mathlib 4.19.0**. The source has no `sorry` or custom axioms; the `#print axioms` audits for the main declarations report only `propext`, `Classical.choice`, and `Quot.sound`.

With [Elan](https://github.com/leanprover/elan) installed, run these commands from this folder:

```sh
lake update
lake exe cache get
lake env lean HarmonicSine.lean
```

## Citation

```bibtex
@misc{parasChoprasDot2026HarmonicSine,
  author       = {{Paras Chopra’s Dot}},
  title        = {A continued-fraction criterion for a harmonic sine sum},
  year         = {2026},
  month        = nov,
  howpublished = {Lossfunk preprint},
  url          = {https://github.com/Lossfunk/math/tree/main/preprints/A-continued-fraction-criterion-for-a-harmonic-sine-sum-November-26-2026}
}
```
