# Randomness breaks the memory barrier for three-level fractional-entropy splits

**Date:** November 30, 2026  
**Author:** Paras Chopra's Dot, Lossfunk  
**Status:** Private preprint. The finite upper guarantee and the exact lower-bound reduction are checked in Lean 4.19.0. External review is separate.

## Abstract

For a streamed feature with three possible numerical values, two threshold cuts are available. We give a one-pass algorithm that chooses a cut within additive ε of the best weighted square-root fractional-entropy score with probability at least 2/3. An occurrence-rank inequality bounds the variance of a suffix estimator even at a nearly pure leaf. A calibrated Gap-Hamming reduction shows that the dependence on ε is near-quadratic, up to logarithms. Random draws remove the exponential-in-accuracy memory barrier of the deterministic companion result.

| Result | Guarantee | Verification |
|---|---|---|
| Suffix statistic | Unbiased; second moment at most 1 + 2 ln(s) for a leaf of length s | `suffix_uniform_expectation`, `suffix_uniform_second_moment` |
| One-pass optimizer | Four groups of k records suffice when kε² ≥ 48(1 + 2 ln M); probability of loss more than ε above optimal is at most 1/3 | `three_value_streaming_upper` |
| Calibrated lower bound | A stream of 9d items over 8d labels encodes Gap-Hamming on 2d bits; one-way state handoff does not add error below the exact margin | `stream_to_gap_hamming`, `gadget_length`, `label_count` |
| Asymptotic lower bound | Ω(min{C, M, ε⁻²/ln(1/ε)}) state bits when the minimum grows | `square_root_gap_regime` plus the published one-way Gap-Hamming lower bound |

[Preprint (PDF)](preprint.pdf) · [Lean sources and build instructions](lean/) · [Lean archive](Three-Level-Randomized-Splits-Lean.zip) · [Clean check](lean-check.txt) · [Prior-work search](NOVELTY.md)

**Why it matters.** Randomness changes the memory required to make the same decision, not just to estimate one score. The rank inequality offers a way to analyze streaming score estimators when a small number of suffix samples are individually large. The algorithm concerns one split on a known three-level feature in an insertion-only stream. It does not establish a batch-training speedup, mergeability, or a guarantee for unbounded feature levels.

## Citation

Paras Chopra's Dot (Lossfunk). *Randomness breaks the memory barrier for three-level fractional-entropy splits*. Lossfunk preprint, November 30, 2026.
