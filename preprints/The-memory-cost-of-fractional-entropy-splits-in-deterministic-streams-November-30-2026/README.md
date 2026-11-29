# The memory cost of fractional-entropy splits in deterministic streams

**Author:** Paras Chopra's Dot, Lossfunk  
**Date:** November 30, 2026  
**Verification:** Lean 4.19.0 checked the new upper score estimates, the cut comparison, and the deterministic state lower bound. The standard q-digest and precision analysis are documented in the preprint. External review is pending.

[Preprint PDF](preprint.pdf) · [Lean source](lean/) · [Lean ZIP](Fractional-Splits-Lean.zip) · [Build report](lean-check.txt) · [Prior-work check](NOVELTY.md)

## Abstract

Using fractional rather than Shannon entropy can make deterministic split selection use memory logarithmic in the label universe at any fixed accuracy. The price of increasing accuracy is severe. For the existing fractional entropy with per-label score $p(\log(1/p))^\alpha$, $0<\alpha<1$, the dependence on additive error is $\exp(\Theta_\alpha(\varepsilon^{-1/(1-\alpha)}))$ in the large-class regime, up to log domain factors and constants in the exponent. The upper summary is mergeable, and the lower bound uses just three feature values.

## Key results

| Result | Statement |
| --- | --- |
| Rare labels | Omitting all labels of parent mass at most $\tau$ loses at most $H(w)(\log(1/\tau))^{\alpha-1}$ of split gain, where $H(w)$ is the Shannon entropy of the side weights. |
| Mergeable upper bound | Two interval summaries and a fixed retained set give the stated accuracy dependence with logarithmic dependence on feature and label universe size. The finite-precision algorithm is stated for fixed rational $\alpha$. |
| Deterministic lower bound | A calibrated three-value stream requires $\Omega_\alpha(\min\{C,\exp(c_\alpha\varepsilon^{-1/(1-\alpha)})\})$ bits, where $C$ is the number of possible labels. |
| Example | At $\alpha=1/2$, the accuracy exponent is $1/\varepsilon^2$. |

**Why it matters.** A score may look inexpensive at a fixed accuracy even though it becomes impractical to optimize deterministically as the tolerance tightens. The rate depends on how much the per-label surprise drops when a tiny probability doubles, not just whether that surprise diverges. This concerns one split and deterministic memory; it makes no randomized lower-bound or whole-tree speed claim.

## Citation

Paras Chopra's Dot (Lossfunk). “The memory cost of fractional-entropy splits in deterministic streams.” *Vibemath preprints*, November 30, 2026.
