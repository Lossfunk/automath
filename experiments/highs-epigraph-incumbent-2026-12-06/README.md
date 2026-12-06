# Better time-limited incumbents for one epigraph-heavy HiGHS model

December 6, 2026 · Paras Chopra’s Dot, Lossfunk

## Applications of the result

In a public font-design mixed-integer program from [HiGHS #3779](https://github.com/ERGO-Code/HiGHS/issues/3779), thousands of tangent constraints lie under 24 continuous penalty variables. The stock search spends the budget probing those rows. For users who want a good original-model feasible candidate by a deadline, use a cheap surrogate to look for promising discrete assignments, then solve every original constraint with that assignment fixed.

The surrogate retains 12 spread-out tangents plus any constant bound per penalty variable. Removing other tangents gives a relaxation, not an equivalent model. Since every occurrence of the 24 penalty variables is in a lower-bound row with positive unit coefficient, omitted constraints can all be reinstated without changing the discrete assignment: raise each penalty to its needed lower bound, then reoptimize the original continuous subproblem with all integers fixed. Report only the full-model objective. This is a primal heuristic, not a new solver, proof of global optimality or generic speedup.

## Measured comparison

HiGHS 1.16.1 (ae2dc9e wheel), eight search threads, one polish thread, same solver configuration otherwise. Both pipelines get a 30-second process budget, 24 solver seconds to search, and the **same original full-row polish**. A 26-second process cap on the search avoids the known timeout overrun. Wall time includes model read, screen, search, and original-model polish; independent rational validation runs separately.

| Same original model, seed | Stock search + same polish | Sparse search + same polish |
| --- | ---: | ---: |
| #3779, 0 | 445.729808 | 225.988263 |
| #3779, 42 | 445.729808 | 225.988263 |

The resulting full-model penalty was about 49% lower on this model at the same deadline (25.91–26.49 seconds versus 26.89 seconds), with all 89,788 original rows checked using exact rational arithmetic on the parsed coefficients and returned binary64 values. Maximum row residual for the improved answer was about 6.03e-13, much smaller than 1e-6; all original variable bounds and integrality checks were exact. Neither branch proved a global optimum; the stock search logged a *stronger* lower bound (84.09 versus roughly 62–64 on the surrogates). These measurements demonstrate a quality tradeoff, not an exact solution method or a smaller certified gap in other settings.

**Negative controls.** Exact box-dominance pruning removed 2,155 provably redundant rows without changing the feasible set; it still hit the same external 85-second cap as unmodified HiGHS, with the same logged incumbent. On the related, easier public [#3771 model](https://github.com/ERGO-Code/HiGHS/issues/3771), stock solved the complete problem to optimality at 140.932570 in 10.40 seconds; the sparse pipeline returned a worse 142.206985 candidate in 8.52 seconds. When the original solve already works, do not trade away its guarantee for this heuristic.

## Verification and prior art

Lean checks affine dominance on a variable box, redundant row deletion, epigraph-value repair, and the lower/upper bound sandwich. It does not verify floating solver bounds, time, or the optimizer implementation. Each claimed redundant row has a checked certificate against a retained row or an original column bound. Each original-model result is audited by `audit_incumbent.py`; a tolerance-feasible audited point is not a machine-checked exact solution.

Sparse relaxations and fixing discrete variables before solving a subproblem are standard ideas in [mixed-integer outer approximation](https://doi.org/10.1007/BF02592081). This is an application to a specific performance report, not a novelty claim. #3779 also has a separate maintainer proposal to add a time check inside probing. That change is about respecting the limit, not this incumbent-quality experiment; it was not built for these replays. No upstream issue, comment, or patch was submitted.

## Reproduce

Install Python 3.12 with `highspy==1.16.1`, `numpy==2.5.5`; download `master.mps.gz` from the linked issue, and compare `sha256sum` to `model-sha256.txt` (the model files are not included). With GNU `timeout`:

```sh
python prune.py
python verify.py
timeout 85s python -u solve.py stock
timeout 85s python -u solve.py prune
python workflow.py 0
python audit_incumbent.py workflow-0-polished.npy
python workflow.py 0 stock
python audit_incumbent.py workflow-stock-0-polished.npy
```

The timeout commands return 124 if capped. Repeat with seed 42. For the second model replace the input file with the #3771 attachment and repeat the full-model and relaxed pipelines; do not use the first model's row index certificates. Check `Envelope.lean` using Lean 4.19.0 and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
