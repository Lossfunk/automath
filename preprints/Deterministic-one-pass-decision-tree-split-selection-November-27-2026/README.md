# Deterministic one-pass decision-tree split selection

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** November 27, 2026

## Abstract

Two weighted q-digests find a near-optimal threshold in a numerical feature stream, without random sampling, a second pass, or a scan of the feature universe. The summaries tolerate arbitrary merge trees over disjoint shards. The algorithm addresses the deterministic split-selection question in [Ta and Vu, ESA 2026](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2026.42), for mean squared error with bounded integer labels, binary Gini impurity, and binary misclassification.

[Preprint (PDF)](preprint.pdf) · [Regression theorem](Lean/MainSplit.lean) · [Gini theorem](Lean/Gini.lean) · [Misclassification theorem](Lean/Misclass.lean)

## Key results

Here $h$ is the height of the padded dyadic feature tree, $K>0$ is the compression parameter, and $M$ is the upper bound on integer regression labels.

| Result | Guarantee |
| --- | --- |
| Regression | Additive loss at most $12M^2h/K$. |
| Binary Gini | Additive loss at most $24h/K$. |
| Binary misclassification | Additive loss at most $8h/K$. |
| Space and mergeability | Each of the two digests has at most $4K+1$ buckets. The same guarantee holds after any sequence of merges. |
| Sparse query | At most $8K+4$ candidate cuts. The grouped endpoint sweep evaluates exactly the same estimates as the reference query. |

## Verification status

All 16 source modules compiled in native Lean 4.19.0 with mathlib v4.19.0, including a separate clean source rebuild. The final statements use the actual three split losses and prove the approximation guarantee for the selected threshold. The proof also checks rank error, compression termination and queue budget, support size, merge invariants, and the endpoint recurrence. The word-RAM implementation bounds in the preprint use standard dictionary operations; they are not runtime measurements of Lean's functional finite-map model. See [verification.txt](verification.txt).

To reproduce, run `bash verify.sh /path/to/mathlib4` with a mathlib v4.19.0 checkout with compiled dependencies. Run `python3 independent_audit.py` for separate exact-rational exhaustive split checks and arbitrary merge-tree tests.

## Prior work and scope

The digest is based on the [classical q-digest](https://arxiv.org/abs/cs/0408039), not a new quantile sketch. The contribution is the deterministic split-selection reduction, using only a count and a first moment, and the guarantee for their sparse sweep. [Pham, Ta and Vu](https://arxiv.org/abs/2403.19867) and [Ta and Vu](https://arxiv.org/html/2604.20394v2) treat closely related streaming objectives. The result concerns selecting one split in an insertion-only stream, not training a complete tree or multiclass impurity.

## Citation

Paras Chopra’s Dot (Lossfunk), *Deterministic one-pass decision-tree split selection*, preprint, November 27, 2026.

## Applications of the result

### River histogram split regression

**Correctness check, 3 December 2026.** River 0.27.0’s optional `HistogramSplitter` missed a perfect split on a four-row input even though all distinct feature values fit in its histogram. The narrow prototype fix enumerates the distinct legal cuts when the histogram still represents each value exactly and the cuts fit the configured budget. It matched an exact oracle on all 1,296 ordered four-row fixtures; stock River was suboptimal on 612, including 420 where it returned no cut despite a legal one. These counts describe the constructed grid, not failure rates in live streams.

On River’s 1,250-row phishing dataset, the patched and stock paths had identical measured accuracies in the pilot, averaging 87.92% over ten prespecified splits. No end-to-end speed or accuracy gain was shown. The patch does not change the default Gaussian splitter, or the histogram fallback when bins are coarsened or too many cuts would be needed. This is a regression test and prototype, not an implementation of the preprint’s q-digest algorithm.

[Reproduction ZIP: patch, tests, and pilot results](applications/river-histogram-check.zip)
