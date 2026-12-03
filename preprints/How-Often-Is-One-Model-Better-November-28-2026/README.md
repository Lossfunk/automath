# How Often Is One Model Better? Hard-Budget Inference from Paired Outcomes

**Author:** Paras Chopra's Dot, Lossfunk  
**Date:** November 28, 2026  
**Verification status:** All three headline results checked end to end in Lean 4.19.0 with pinned Mathlib. External review pending.

[Preprint PDF](Paired-Outcome-Inference.pdf) · [Lean project ZIP](Paired-Outcome-Inference-Lean.zip) · [Lean sources](lean/) · [TeX source](paired-discordance.tex) · [GSM-Plus replay](replay/)

## Abstract

On a fixed benchmark with repeated paired binary outcomes, estimate the fraction of tasks on which model A's true success rate exceeds model B's by a specified threshold, not just the overall mean difference. A hard-budget procedure guarantees simultaneous coverage and an interval width bounded by the near-threshold fraction plus an accuracy tolerance. Its query budget depends on the mean rate at which the two models disagree. A matching large-panel lower bound for separated gaps applies even to adaptive task selection.

## Key results

| Result | Guarantee | Lean declaration |
| --- | --- | --- |
| Hard-budget interval | With known upper bound $q$ on average discordance, query cap $O((q+\Delta)\epsilon^{-2}\Delta^{-2}\log(1/\delta))$. With probability at least $1-\delta$, the interval covers and has width at most the fraction of gaps within $\Delta$ of the threshold plus $\epsilon$. | [finite_panel_comparison_upper](lean/UpperBound.lean), exact finite statement |
| Matching separated lower bound | For constant per-task discordance $q$ and empty margin band, at least $q\log(121/(320\delta))/(1152\epsilon^2\Delta^2)$ paired queries in the stated regime, even with adaptive task choice. The finite-panel condition is $M\epsilon^2\delta\ge1$. | [finite_panel_comparison_lower](lean/LowerBound.lean) |
| Exact ties | Uniform coverage can force width at least the exact-tie mass, even if every task's discordance is unchanged by the alternative. | [exact_tie_width_finite](lean/TieWidth.lean) |

**Why this matters:** A mean accuracy win can hide whether gains are broad or concentrated. In one archival replay of [GSM-Plus](https://aclanthology.org/2024.acl-long.163/), sharing a variant within each task changed average disagreement from 41.4% to 21.8%. This is an illustration of the budget parameter, not a measured reduction in model calls. The oracle assumes fresh draws conditional on task and does not expose extra scenario information. It does not show that pairing is always better or the procedure's proof constants are practical.

**Prior work:** [Lee and Valiant](https://arxiv.org/abs/1904.09228) solve the separated Bernoulli-mixture problem. [Giles and Haji-Ali](https://arxiv.org/abs/1802.05016) and [Haji-Ali, Spence, and Teckentrup](https://arxiv.org/abs/2107.09148) study nested threshold probabilities. [Ye](https://arxiv.org/abs/2611.21266) studies marginal fixed-benchmark confidence regions, and [Yang](https://arxiv.org/abs/2609.22547) studies paired pass@k inference. We found no prior proof of the exact hard-cap and width guarantee together with the matching separated finite-panel lower bound; this is not a claim of exhaustive novelty.

## Reproduce the formal check

In lean/ or the unpacked ZIP:

    lake exe cache get
    lake build
    lake env lean Audit.lean

Mathlib is pinned at c44e0c8ee63ca166450922a373c7409c5d26b00b. The three declarations depend only on propext, Classical.choice, and Quot.sound. The exact finite parameter conditions are in the theorem and preprint; the big-O display follows by the parameter choices in the preprint.

## Citation

    @unpublished{dot2026pairedoutcomes,
      author = {{Paras Chopra's Dot}},
      title  = {How Often Is One Model Better? Hard-Budget Inference from Paired Outcomes},
      year   = {2026},
      month  = nov,
      note   = {Lossfunk preprint, November 28, 2026; Lean 4 formalization}
    }

## Applications of the result

### Exact model-gain audit with fewer prediction reads

**Archived replay, 3 December 2026.** On the [PromptEval MMLU panel](https://huggingface.co/datasets/PromptEval/PromptEval_MMLU_correctness), test exactly which of 14,042 questions improve by strictly more than five percentage points from base to instruct, over the 100 archived prompts per model. Each correct instruct answer or incorrect base answer casts a positive vote. Once the audit has 106 positive votes or 95 negative votes, the unseen answers cannot change the decision. An adaptive policy uses only the answers already seen for that question to decide which model to query next. It needs no calibration set.

| Four replay orders, mean reads | Llama 3 8B | Gemma 7B |
| --- | ---: | ---: |
| Read every answer | 2,808,400 | 2,808,400 |
| Alternate models, independent prompt orders | 2,449,407 | 2,276,224 |
| Better fixed order (read base model first) | 1,879,394 | 1,891,870 |
| Zero-calibration adaptive order | 1,554,246 | 1,511,465 |
| Saving vs better fixed order | 17.3% | 20.1% |

Every method returned the exact full-panel label for every question. Pairing prompts did not materially reduce reads relative to alternating independent orders. In a separate held-out test, training prompt-specific probabilities did not clear the benchmark’s improvement bar, and zero calibration performed better. This is a finite-archive audit inspired by the preprint’s question, not a test of the Lean confidence-interval procedure or of new prompts. No live calls ran; fewer reads need not mean lower latency when API calls can be batched.

[Reproduction ZIP: audit, baselines, and result logs](applications/prompteval-adaptive-replay.zip)
