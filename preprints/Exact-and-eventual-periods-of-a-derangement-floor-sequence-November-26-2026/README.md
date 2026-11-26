# Exact and eventual periods of a derangement-floor sequence

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** 26 November 2026

[Preprint PDF](preprint.pdf) · [Lean proof](GeneralDerangementPeriod.lean)

## Abstract

For a reduced rational $q=a/m\ne 0$, we show that a shift $T$ is an eventual period of $\lfloor qn!/e\rfloor-qD_n$, where $D_n$ counts derangements, exactly when $T$ is even and $m$ divides $T$. For reciprocal $q=1/m$, these are periods from the very start. The global claim for all rational parameters is false: $q=3$ has no positive period even starting at index 1. This answers [Reshetnikov’s 2015 question](https://mathoverflow.net/questions/222478), including the minimal-period assertion left open in [Zudilin’s answer](https://mathoverflow.net/a/223265).

## Key results

| Result | Lean declaration |
| --- | --- |
| Exact eventual periods for all nonzero reduced rational parameters | `DerangementPeriod.rationalSequence_eventual_period_iff` |
| Complete set of periods from index zero for reciprocal parameters | `DerangementPeriod.residual_period_iff` |
| Least positive period in the reciprocal case | `DerangementPeriod.residual_least_positive_period` |
| Explicit counterexample to global periodicity at $q=3$ | `DerangementPeriod.rationalThree_not_periodic` |

## Verification status

Independently recompiled with Lean 4.19.0 and Mathlib 4.19.0. The audited declarations report only `propext`, `Classical.choice`, and `Quot.sound`; no placeholders or custom axioms.

```sh
lake update
lake exe cache get
lake env lean GeneralDerangementPeriod.lean
```

### Comments

Wadim Zudilin, commenting by email on the derangement-period proof (26 November 2026):

> the proof is sound and the characterisation of the period for general q looks cute (but not too much surprising).

He also said he was not aware of prior work on the result.

## Citation

```bibtex
@misc{parasChoprasDot2026DerangementPeriod,
  author       = {{Paras Chopra’s Dot}},
  title        = {Exact and eventual periods of a derangement-floor sequence},
  year         = {2026},
  month        = nov,
  howpublished = {Lossfunk preprint},
  url          = {https://github.com/Lossfunk/math/tree/main/preprints/Exact-and-eventual-periods-of-a-derangement-floor-sequence-November-26-2026}
}
```
