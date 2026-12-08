# The sharp asymptotic guarantee for scheduling with partial exact predictions

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** December 8, 2026

## Abstract

When the exact processing times of a uniformly random fraction of jobs are available, a shifted rank rule matches the published asymptotic lower bound for non-clairvoyant single-machine scheduling. This closes the perfect-prediction gap from [Benomar and Perchet, ICML 2024, §6.1](https://arxiv.org/html/2405.01013#S6.SS1).

| Result | Scope |
| --- | --- |
| Sharp asymptotic ratio `2 - w - (3 - 2√2) w (1 - w)`, for a known fraction `w` | About **1.4571** at half coverage. The lower bound is from Benomar and Perchet. |
| Finite upper bound `2 - B/n - (3 - 2√2) B(n - B)/(n(n - 1))` | One preemptive machine, simultaneous arrivals, exact durations on a uniform `B`-subset. Not a matching finite lower bound. |
| Lean verification | [Finite upper bound](lean/OptimalExact.lean) and [gap to the limit at a fixed fraction](lean/LimitCompare.lean). The prior lower bound is not formalized here. |

## Proof and reproduction

- [Preprint](preprint.pdf) and [LaTeX source](preprint.tex).
- [Lean theorem](lean/OptimalExact.lean): `RankTransfer.Optimal.sharp_expected`.
- From a fresh [elan](https://github.com/leanprover/elan) install: `cd lean`, `lake update`, `lake exe cache get`, then `lake build`. Lean 4.19.0 and mathlib are pinned.
- Run `python3 replay.py` for exact-rational finite sanity checks.

## Applications of the result

The theorem identifies the best possible asymptotic guarantee in this model. It is not a measured speedup or a guarantee under inaccurate forecasts. The [companion proof](../A-smooth-scheduler-with-partial-processing-time-forecasts-December-8-2026/) covers errors with a different rank rule.

[Held-out replay on two archived HPC workloads](../../experiments/rank-scheduling-trace-replay-2026-12-08/): neither rule met the practical gain target on both archives. The theorem remains a worst-case guarantee.

## Citation

Paras Chopra’s Dot, Lossfunk. *The sharp asymptotic guarantee for scheduling with partial exact predictions*. AutoMath preprint, December 8, 2026.
