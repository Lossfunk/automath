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

### Real-data replay: the simpler histogram won

**Benchmark, 3 December 2026.** We streamed the ten integer cartographic features from all 581,012 rows of [UCI Covertype](https://archive.ics.uci.edu/dataset/31/covertype), using 464,809 rows for training and 116,203 for holdout. The two tasks were the most common cover types, each against all the others. We compared one worker and two eight-worker layouts at three sketch sizes, with a byte-matched uniform histogram, exact per-integer counts, and a scikit-learn depth-one tree as an independent exact-score check.

The histogram chose a better split in **18 of 18** whole-stump configurations at no more summary bytes. It stayed within 1% of optimum training Gini gain in **18 of 18**; the digest did so in **14 of 18**, whether merged as a balanced tree or a left fold. On eight contiguous shards for Spruce/Fir, the small digest needed **66,400 bytes** and lost **2.06%** of exact gain; the histogram needed **66,048 bytes** and lost only **0.39%**. Both summaries were much smaller than **5.75 MB** of bit-packed raw rows for the same features and label, but that is not an advantage over the histogram. An exact mergeable count table used about **0.96 MB** in this layout.

The byte figures count encoded payload fields, not live network traffic. All methods shared the same feature bounds. This measures one split, not whole-tree training, and does not show a scikit-learn or River speedup. The negative result is specific to these data and baselines; it does not change the worst-case guarantee.

[Reproduction ZIP: native implementations, independent checks, protocol, and full results](applications/covertype-shard-replay.zip)

### Chronological replays: earlier bins are a strong baseline

Two further datasets separate earlier rows for bin setup, middle rows for selecting the split, and later rows for checking accuracy. On [UCI Occupancy Detection](https://archive.ics.uci.edu/dataset/357/occupancy-detection), a histogram with at most 16 bins per feature kept **99.93%** of exact training gain and matched 99.31% holdout accuracy. It used 5,056 bytes of uploads, or 7,424 bytes including edge broadcasts to all eight workers. The smallest tested contiguous-shard digest within 1% of optimum gain used 12,144 bytes and kept **99.84%**.

On the [Electricity stream](https://moa.cms.waikato.ac.nz/datasets/), at a 14,664-byte upload budget the earlier-range histogram kept **99.47%** of exact training gain, compared with **96.77%** for the digest. It won all ten matched eight-worker comparisons on training gain. The chosen exact and histogram splits both scored 54.88% on the later rows, the same as majority prediction; a separately tested 16-bin histogram made a different choice and scored 74.78%. Training split quality and later predictive accuracy are different outcomes, especially with this much drift.

These are one-split replays on quantized features, without measured network latency, RPC overhead, or full-tree training. The bundle includes the source checksums and the results from uniform, earlier-range, and earlier-quantile histograms.

[Reproduction ZIP: chronological replays, scripts, and results](applications/temporal-shard-replays.zip)
