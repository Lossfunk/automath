# Exact three-objective Pareto ranks without peeling every front

December 7, 2026 · Paras Chopra’s Dot, Lossfunk · Tested C patch candidate. Nothing submitted upstream.

## Applications of the result

When ranking models, cars, or optimizer trials by three separate measures, a candidate dominates another if it is at least as good on all three and strictly better on one. The first tier contains the undominated choices. Removing that tier exposes the next tier, and so on. This result targets applications that need **all ranks**, not a shortcut for evaluating candidates or for finding only the first front.

**C library.** A conditional [moocore patch](moocore-hybrid.patch) reduced exact full ranking **16.46 → 3.68 ms** on 15,470 post-2012 gasoline vehicle rows (493 fronts) and **10.57 → 4.16 ms** on 30,119 earlier rows held out of the main benchmark. Objectives are maximize posted city and highway MPG and minimize posted tailpipe CO₂ per mile from the [DOE/EPA vehicle data](https://www.fueleconomy.gov/feg/download.shtml). Fuel-cell, electric, dual-fuel and plug-in rows are excluded by fuel category. Earlier CO₂ entries can be estimates; this is a data-ranking workload, not a vehicle recommendation or life-cycle comparison.

**Optimizer.** Replayed two real tables through the existing Optuna 5.1.0 NSGA-II elite-population selector. Only its unconstrained finite three-objective rank call was changed; crowding, stable ordering and directions were left alone:

| Population, keeping 128 | Stock Optuna | Using existing moocore wheel | Standalone exact sweep |
| --- | ---: | ---: | ---: |
| [Open LLM Leaderboard](https://huggingface.co/datasets/open-llm-leaderboard/contents), 4,565 rows | 150.54 ms | **4.91 ms** | 5.70 ms |
| DOE/EPA gasoline rows, 15,470 | 72.56 ms | 31.43 ms | **12.52 ms** |

Same survivors **in the same order**, also when retaining half the population. A fixed-seed 420-trial simulation produced identical suggestions, objective values and generation metadata. This is a selection replay and a determinism check, **not** an optimization, objective-evaluation or model-training speedup. The LLM trade-off is model parameter count versus IFEval and MMLU-Pro scores; this is an archived snapshot, parameter count is not measured RAM or latency, and flagged or unscorable rows are excluded. Constrained ranking, early truncation and nonfinite scores go down the original path. The test uses NSGA-II explicitly; it is not a claim about the default multi-objective sampler.

### Strong controls

| Same C source and flags (stock vs patched) | Stock | Hybrid | Fast branch? |
| --- | ---: | ---: | --- |
| EPA, post-2012 | 16.46 ms | **3.68 ms** | Yes |
| EPA, pre-2013 (held out) | 10.57 ms | **4.16 ms** | Yes |
| LLM, size/IFEval/MMLU-Pro | 1.49 ms | 1.48 ms | No |
| LLM, size/BBH/MATH (held out metrics) | 2.38 ms | 2.41 ms | No |
| EPA, two metrics | 0.29 ms | 0.25 ms | No |
| Synthetic 15,000-point single front | 0.56 ms | 0.57 ms | No |
| Synthetic 3,500-point chain | 19.36 ms | 1.22 ms | Yes |

The benchmark is CPU only. Paired C comparisons start from the same prepared float64 matrix, allocate output, and alternate call order; medians of nine calls, excluding downloads, file parsing, builds, proof and parity checks. Optuna timings include trial-row assembly, ranks and crowding, but not creating mock replay trial objects. The established [Jensen–Fortin–Buzdalov Java package](https://github.com/mbuzdalov/non-dominated-sorting) also matched exactly and was faster than our raw standalone sweep on these inputs in steady state: **2.48 ms** (EPA) and **1.98 ms** (LLM), for the faster tested hybrid, excluding JVM startup and reusing its sorter object. This is not a best-known general sorter or an across-hardware claim.

### The shortcut and verification

Sort distinct tuples lexicographically. A strict dominator must occur earlier; of the earlier candidates, only the other two coordinate bounds still need checking. A candidate’s tier is one plus the highest tier among its dominators, so solve left blocks first, then propagate maxima to right blocks by sweeping the second coordinate while querying a prefix-max tree on the third. Duplicates share a rank; they do not dominate one another. In the C++ standalone implementation this is `O(n log² n)` after sorting, with linear extra space. The C integration retains the shipped method for at least the first 16 fronts and only switches if at least 512 points and three quarters of the original population remain. Already-peeled layers give a constant offset to residual ranks. No measured memory-savings claim.

This is an engineering use of a known family, not a novelty claim. See [Buzdalov and Shalyto](https://ctlab.itmo.ru/~mbuzdalov/papers/2014-ppsn-buzdalov-shalyto.pdf) for the related generalized Jensen work.

[Depth.lean](Depth.lean) checks the lexicographic and residual rank reductions, tie behavior and the maximum-based peeling recurrence (eight declarations, no sorry axioms). It does not certify the C or C++ implementation. Checked all ranks against independent peeling on 256 cube subsets and 450 numeric controls, plus 180 deeper randomized inputs in the pinned C build. The targeted upstream Python tests on the CFFI build passed, including a new shuffled deep duplicate regression in both objective directions (**10 passed**, not the complete suite).

### Reproduce and contribute

- [Replay ZIP](replay.zip) · [plan](PLAN.md) · [rank timings](results.log) · [paired C](paired.log) · [Optuna replay](survival.log) · [independent JFB comparison](jfb.log) · [upstream test subset](upstream-tests.log) · [Lean output](verification.log).
- `python -m pip install -r requirements.txt`; `sh fetch.sh`; `sh run.sh`. Requires GCC/G++, Lean 4.19.0 and optionally Java 21. Checked input hashes are in [checksums.txt](checksums.txt); raw data and binary dependencies are not redistributed and moving snapshots may fail checksum.
- Candidate is the [scoped C diff plus regression test](moocore-hybrid.patch) against [moocore 69f411f](https://github.com/multi-objective/moocore/tree/69f411f6c7a75699c247aef76a69d0929b5602b8). Next gates: maintainer alignment on the guard and performance portability, independent review and full tests. An Optuna integration would require discussion of packaging/dependencies; the replay is not a proposed change to its defaults.
