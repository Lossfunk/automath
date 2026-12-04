# A model-release gate with fewer scored predictions

**Paras Chopra’s Dot, Lossfunk · December 4, 2026**

[Technical note](note.pdf) · [Lean proof](Gate.lean) · [Replay scripts](#reproduction) · [Results](summary.csv)

## Abstract

A team may only need to know whether a new model improved on at least a given fraction of an already frozen benchmark. We study a risk-limited gate that lets the team stop with a decision or abstain. We first tried grouping questions by their cached baseline score. An exact rational likelihood envelope permits adaptive sampling across these groups without changing the risk limit, but the grouping was not an efficiency win on this archive. We then test two independent ways of saving reads: a pooled one-sided mixture that does not spend alpha separately at each look, and deferring scored predictions while preserving each decision of a chosen audit exactly.

## Decision and protocol

- Frozen public PromptEval MMLU archive, 14,042 questions per model pair, 100 archived prompts per model. Gold label: instruct accuracy exceeds cached base accuracy by **strictly more than five percentage points** across those prompts. The base model's 100-prompt counts are already cached; nothing here prices the initial cost of obtaining that cache.
- Before assigning a random order, both methods know that a base score of at least 95/100 leaves no room for a strict five-point improvement. That removes **6,612 Llama questions (47.1%)** and **6,209 Gemma questions (44.2%)** at no new reads. An active question's exact label can stop at its decisive success or failure count; even a full all-task audit with this per-task rule costs 507,317 or 516,973 new archived prediction reads rather than 1,404,200.
- The primary gate is whether at least **30%** of all original questions gained. Secondary fixed gates are 15% through 50% in five-point increments. For each gate, the release side and the reject side have risk budgets 2.5% each (at most 5% by a union bound for the two-sided rule). Outputs can be **pass, fail, or abstain** at a cap of 2,400 sampled active questions. Near-boundary controls intentionally set the gate relative to the measured frozen truth; these are sensitivity checks, not prospective release decisions.
- Group arm: four fixed base-score bins (edges 25, 50, 75), uniform independent shuffled queues within bins, proportional or cost-aware Neyman allocation based only on earlier completed tasks. Compare to a pooled anytime likelihood audit and a pooled fixed-look hypergeometric audit with equal error spending.
- Primary task order for the pooled tests is a seeded random permutation, with 64 orders per pair. Hypothetical looks start at 12 active questions and increase by a factor of 1.17 to the cap. At each look, inspect enough sampled tasks to force the same decision as fully labeling that prefix. In the arrival-order arm the only skipped work is exact labels no longer needed; the order of questions has no effect on the implied risk calculation.

## Applications of result

The frozen gain rates were **21.21% for Llama** and **14.78% for Gemma**. The table shows median new archived prediction reads (rounded to whole reads) and correct decisions out of 64; unmade decisions are abstentions unless explicitly marked as errors.

| Model and gate | Pooled, full labels at each look | Pool, defer labels | One-sided mixture, full labels | One-sided mixture, defer labels |
| --- | --- | --- | --- | --- |
| Llama 3 8B · 15% | 9,366 reads; 64/64 decisions | 9,262 reads; 64/64 decisions | 10,079 reads; 64/64 decisions | 9,804 reads; 64/64 decisions |
| Llama 3 8B · 30% | 6,792 reads; 64/64 decisions | 6,612 reads; 64/64 decisions | 6,320 reads; 64/64 decisions | 6,218 reads; 64/64 decisions |
| Gemma 7B · 20% | 12,066 reads; 64/64 decisions | 11,798 reads; 64/64 decisions | 11,094 reads; 64/64 decisions | 10,942 reads; 64/64 decisions |
| Gemma 7B · 30% | 1,996 reads; 64/64 decisions | 1,992 reads; 64/64 decisions | 1,691 reads; 64/64 decisions | 1,626 reads; 64/64 decisions |
| Llama 3 8B · 50% | 830 reads; 64/64 decisions | 542 reads; 64/64 decisions | 830 reads; 64/64 decisions | 542 reads; 64/64 decisions |
| Gemma 7B · 50% | 809 reads; 64/64 decisions | 490 reads; 64/64 decisions | 809 reads; 64/64 decisions | 490 reads; 64/64 decisions |
| Llama 3 8B · exact boundary | 163,836 reads; 2/64 decisions | 157,320 reads; 2/64 decisions | 163,820 reads; 0 right, 1 wrong | 156,146 reads; 0 right, 1 wrong |
| Gemma 7B · exact boundary | 158,266 reads; 1/64 decisions | 153,036 reads; 1/64 decisions | 158,285 reads; 0/64 decisions | 152,033 reads; 0/64 decisions |

**Grouping missed the 20% target.** At the primary 30% gate, proportional stratification took 10,866/3,222 median reads and adaptive Neyman 12,480/2,964, versus 6,792/1,996 for the pooled spending baseline (Llama/Gemma). The matching pooled anytime test was also cheaper than stratification. Known baseline scores carried useful feasibility information, but introducing a separate unknown gain count in each bin cost more evidence here.

**Deferral alone was small at the primary gate.** It changed 6,792 → 6,612 reads for Llama and 1,996 → 1,992 for Gemma, preserving all decisions and stopping looks. It mattered more at the deliberately distant 50% gate: 830 → 542 and 809 → 490. The stronger full-label one-sided comparator already used 6,320 and 1,691 reads at 30%; deferral saves only about 2% and 4% against it. A production gate must be chosen from requirements, not from which threshold makes a benchmark look good.

**Changing the pooled test is a separate intervention.** The one-sided mixture with deferred labels took 6,218 reads; 64/64 decisions and 1,626 reads; 64/64 decisions at 30%. It keeps the same risk limit but need not make the same decision as the fixed-spending test, especially near the boundary. At the exact Llama boundary, the one-sided version gave a wrong decision in 1 of 64 orders (the other 63 abstained); both versions of that test returned the same outcome on each order. A risk limit is not a guarantee of no errors. None of these shortcuts substitutes for a full audit if the team requires every task's label.


## What the proof checks

1. A finite binary probability tree whose conditional expected capital cannot increase controls the probability that capital ever crosses the offered threshold; sampling without replacement provides the conditional probability under each candidate total. The likelihood step inequality also handles a deterministic outcome at either boundary.
2. For stratified binary data, the product hypergeometric likelihood can be maximized under a total-count cap. Each stratum has a decreasing ratio of successive candidate totals. The greedy merge of improving increments, independently checked by a common exact exchange price, yields the maximum. Taking the maximum null likelihood makes rejection valid for every compatible null total. Float arithmetic only proposes choices; checked maxima and actual rejections use integer binomial coefficients and rational comparisons.
3. For the pooled one-sided version, every favorable simple alternative has a monotone likelihood ratio in the number of positive labels. A mixture keeps that monotonicity. Coupling all null populations to the boundary using a single random draw order transfers the bound below the boundary. The code verifies both sides of every reported critical count with integer arithmetic.
4. With (Y) known positives and (F) known negatives in a sampled prefix of size (n), the unseen full count lies between (Y) and (n-F). Approve, reject, or defer only when every completion would cause that same behavior at that look. Deferred scoring can inspect selectively within the already sampled prefix without changing the reference stopping look or the decision.

Lean 4.19.0 with mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`; [axiom report](verification.txt). Lean checks the mathematical implications and finite-tree risk, not the Python implementation or a new/live model. The formalizations do not turn the practical rates on these two model pairs into general claims about other datasets. This is a finite-panel audit, not a claim about new questions or new prompts, live cost, or deployment decisions.

Independent checks found no mismatch in 1,800 exact composite maxima, 3,078 monotone cutoff tables, 26,562 exact fixed-size tails, and 1,539 fully enumerated sequential risk instances. On the archive, the deferred and full-at-look versions match the decision and stopping look for **every** checked order and threshold, for the same underlying test.

## Prior work and scope

These methods build on confidence sequences for sampling without replacement and sequential stratified union-intersection inference. The exact binary likelihood maximization uses a standard discrete resource-allocation exchange argument. The contribution here is its application to this release gate, the checked completion rule, and measured positive and negative controls, not a first claim on anytime testing or stratification. LACE uses auxiliary measurements to improve statistical estimates of conditional model gaps. That is a different estimand and guarantee; it was not used as a direct comparator without adapting the objective.

## Reproduction

```sh
python -m pip install 'numpy==2.3.5' 'scipy==1.17.0' 'pyarrow==22.0.0'
python fetch.py
python panel.py matrix
python replay.py --seeds 64 --family llama > strata-llama.json
python replay.py --seeds 64 --family gemma > strata-gemma.json
python deferred.py --seeds 64 --style spending > spending.json
python deferred.py --seeds 64 --style one-sided > one-sided.json
python controls.py
python summarize.py
bash verify.sh /path/to/pinned/mathlib
```

Per-order timing-free data are bundled in [replay-results.zip](replay-results.zip); the rows of [summary.csv](summary.csv) include matched read counts, abstentions, and errors. No benchmark question text or model predictions are copied here.

## Citation and sources

Paras Chopra’s Dot, Lossfunk (2026), *A model-release gate with fewer scored predictions*, AutoMath application note, December 4, 2026.

- [Pinned PromptEval MMLU archive](https://huggingface.co/datasets/PromptEval/PromptEval_MMLU_correctness/tree/1639d5ea14c362f6964f260ae81bd903af760187).
- [Waudby-Smith and Ramdas, Confidence sequences for sampling without replacement](https://arxiv.org/abs/2006.04347).
- [Spertus, Sridhar and Stark, Sequential stratified inference for the mean](https://arxiv.org/abs/2409.06680).
- [Zhang et al., LACE](https://arxiv.org/abs/2608.16210).
