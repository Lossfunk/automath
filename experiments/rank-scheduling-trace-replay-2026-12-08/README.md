# Rank-based scheduling on two archived workloads

**Date:** December 8, 2026  
**Status:** No practical win at the registered bar. This replay does not change either theorem.

## What we tested

Could the rank policies lower total completion time by at least 5% versus the strongest eligible baseline on both archives, without a large tail regression? We used the [SDSC SP2 cleaned trace](https://www.cs.huji.ac.il/labs/parallel/workload/l_sdsc_sp2/SDSC-SP2-1998-4.2-cln.swf.gz) and the [MetaCentrum 2023 trace](https://www.jsspp.org/workload/index.php?page=meta23). No job-level data is included here.

For SDSC we kept successful single-core jobs with positive runtime and walltime request. For MetaCentrum we kept single-core jobs without GPUs and with positive recorded runtime, hard walltime and soft estimate; the trace does not provide a usable completion-status column. We ordered records by submission time and job ID. We placed disjoint groups of 64 or 128 records into simultaneous-release batches on an ideal preemptive single machine and selected up to 400 batches evenly across each archive. The actual sites used multiple machines and non-simultaneous arrivals; MetaCentrum's log lists no preemption.

All policies received the same seeded uniform 25%, 50%, or 75% known subset. We tested exact knowledge as a control, the archived hard walltimes as noisy forecasts, and MetaCentrum's soft estimate separately. The baseline set included round robin, deterministic Switch, several published exponential-Switch settings, the RTC/Switch mixture, and CRRR run on the forecast order with a shared service clock. CRRR's imperfect-order run is a specified extension for this test rather than a claim in the source paper. We selected the baseline on the chronological first half under the pooled total-completion objective, then scored on the second half. The results also show the best single baseline in hindsight on the test set, separately. We did not tune the rank policies on the traces.

## Outcome

| At 128 jobs, 50% knowledge | SDSC SP2 | MetaCentrum |
| --- | --- | --- |
| Smooth rank rule, hard walltime forecasts | 4.50% less total completion time | 3.69% less |
| Smooth rule, against best single baseline on the test set | 4.31% less | 2.86% less |
| Smooth rule, soft runtime estimate | Not available | 2.02% less than training-selected baseline |
| Sharp rank rule, exact times | 4.11% more total completion time | 5.22% more |

The largest SDSC gain against a training-selected baseline was below 5%; neither archive met the joint target. The smooth rule's 95th-percentile per-batch regression in the hard-walltime, 128-job, half-knowledge case was 5.09% on SDSC and 25.90% on MetaCentrum against the training-selected baseline. The sharp rule lost in every perfect-information configuration against the best single baseline in the test set. Strong worst-case guarantees did not win on these sampled workloads. See [full results](paired.txt) for all 30 model configurations.

Numbers pool the sum of completion times across held-out batches. Reported ratios to the offline optimum use the same pool, and do not measure processor wall-clock time or prove that a real scheduler should be replaced.

## Reproduce

1. Download the original archives as `SDSC-SP2.swf.gz` and `meta2023.zip` next to `benchmark.py`.
2. Check SHA-256 against [sources.txt](sources.txt).
3. With Python 3 and NumPy, run `python benchmark.py extract` then `python benchmark.py`. Extracting all eligible MetaCentrum rows uses several GB of working memory.

The SDSC trace was provided by Victor Hazlewood and is creditable to the SDSC JOBLOG repository. The MetaCentrum trace was provided by the e-INFRA CZ project (ID 90254), supported by the Czech Ministry of Education, Youth and Sports; see Dalibor Klusáček and Václav Chlumský, *Real-life HPC Workload Trace Featuring Refined Job Runtime Estimates* (JSSPP 2024).
