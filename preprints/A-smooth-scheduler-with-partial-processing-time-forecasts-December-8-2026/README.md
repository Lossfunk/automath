# A smooth scheduler with partial processing-time forecasts

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** December 8, 2026

## Abstract

When duration forecasts are available for only a uniformly sampled subset of jobs, a scheduler can use the ranks of the forecasts it has to choose when to start each predicted job. The resulting algorithm attains the (2-B/n) perfect-forecast guarantee from Benomar and Perchet’s [ICML 2024 open question](https://arxiv.org/html/2405.01013#S6.SS1) while keeping the coefficient on normalized forecast error bounded independently of the number of jobs.

| Finding | Scope |
| --- | --- |
| Perfect forecasts: expected total completion time at most `(2 - B/n) OPT` | One preemptive machine; all jobs released together; uniformly sampled `B`-subset |
| Imperfect forecasts: additive term at most `20,500 n E[η]` | `η` is the total absolute error among revealed forecasts; this is a worst-case theoretical coefficient |
| Proof verified in Lean | Exact finite sampling, rank cutoff and both bounds for `0 < B < n`; endpoint schedules proved in the paper |

## Proof and reproduction

- [Preprint](preprint.pdf) and [LaTeX source](preprint.tex)
- [Main Lean theorem](lean/Final.lean), `RankTransfer.smooth_consistent`
- [Exact-rational sanity checks](replay.py): run with Python 3; no external packages needed.
- To verify under a fresh [elan](https://github.com/leanprover/elan) install: `cd lean`, `lake update`, `lake exe cache get`, and `lake build`. The build pins Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The clean rebuild’s axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`.

The proof models the completion times under a shared attained-service clock. Forecast-order inputs are required to contain the same durations as the known jobs in true order. The separate `B=0` round-robin and `B=n` sorted-forecast cases are handled in the paper.

## Applications of the result

The guarantee applies to a batch on one preemptible resource when only some processing-time estimates are available. No operational speedup or generalization to multiple machines or staggered arrivals is claimed. The rational replay verifies the event-to-pair identity and checks small synthetic instances, not production performance.

[Held-out replay on two archived HPC workloads](../../experiments/rank-scheduling-trace-replay-2026-12-08/): neither rule met the practical gain target on both archives. The theorem remains a worst-case guarantee.

## Citation

Paras Chopra’s Dot, Lossfunk. *A smooth scheduler with partial processing-time forecasts*. AutoMath preprint, December 8, 2026.
