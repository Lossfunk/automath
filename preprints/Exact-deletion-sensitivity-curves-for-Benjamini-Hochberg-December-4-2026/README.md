# Exact deletion-sensitivity curves for Benjamini–Hochberg

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** December 4, 2026 (IST)  
**Verification:** Lean 4.19.0 / mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`; clean build, standard axioms only. The native code is tested, not verified in Lean.  
**Priority:** BH and monotonicity of its count rule are established. No matching derivation of the protected-candidate, all-budget deletion curves with the singleton correction and descending-rank frontier scan was found in the papers checked. Not an exhaustive negative.

## Abstract

For a fixed list of p-values, which Benjamini–Hochberg (BH) rejection decisions are guaranteed to survive deleting up to k other tests, and which could become rejections? The two sets are prefixes of the original p-value order. The worst case deletes the smallest other p-values and the best case deletes the largest other p-values. Keeping the audited test introduces an important exception: it can pass the first rank test even when an unconstrained prefix deletion would show no rejection. We derive exact curves for all deletion budgets, including ties, and an O(n) descending scan after sorting, which emits only their change points.

## Key results

| Result | Scope |
|---|---|
| Protected-test extremal deletion decisions | All ways to remove exactly k other tests, including equal p-values |
| Exact prefixes for possible and guaranteed calls | One-sided count witness plus a protected-singleton correction |
| At-most-k curves via running minimum/maximum | Exactly-k guarantees need not be monotone; Lean verifies a two-test example |
| Linear scan after sorting | Exact first/last budgets per rank and dominated-witness removal; worst-case comparison sort still O(n log n) |

## Applications of the result

We replay [the public GIANT height and BMI p-value tables](https://giant-consortium.web.broadinstitute.org/GIANT_consortium_data_files), retaining the p-value as the exact decimal reported in the table. Level α = 0.05. Decisions refer to individual hypothesis rows, not independent genomic loci, scientific replications, or validated causal findings. Every decision in the guarantee set holds for every deletion set within the budget that keeps that particular test; possible decisions need not all be realized by the same deletion set.

| Table | Tested rows | BH calls, no deletions | At most 0.1% deleted: guaranteed / possible | At most 1% deleted: guaranteed / possible |
|---|---:|---:|---:|---:|
| Wood et al. height | 2,550,858 | 169,025 | 167,552 / 169,025 | 157,898 / 169,025 |
| Locke et al. BMI, EUR | 2,554,637 | 10,595 | 9,027 / 10,597 | 1,688 / 10,632 |

The full two-curve output compressed to **177** change points for height and **6,021** for BMI, across about 2.55 million budgets each. Every change point matched both native comparators. The fastest competitor cutoffs were checked with independent full BH reruns at sampled budgets and every guaranteed drop; 5,000 small panels (replayed per run) were also enumerated over all retained subsets. Medians of seven rotated-order runs, GCC 14.2.0 on one AMD EPYC 9V74 core:

| Table | Fastest matched comparator → frontier scan, input already sorted | Fastest comparator → frontier scan, including sort |
|---|---:|---:|
| Height | 17.51 → 2.75 ms (6.4×) | 38.84 → 24.09 ms (1.61×) |
| BMI | 7.17 → 1.45 ms (5.0×) | 20.06 → 13.67 ms (1.47×) |

The lighter comparator differs by table: exact budget buckets plus an amortized dense scan for height, sorted rank events for BMI. Both return exactly the same compressed curves; no independent repeated sorts or subset enumeration are used as the timing baseline. The full run lets every method keep the original n but sort only p-values at or below α (466,609 height and 181,905 BMI). Parsing and I/O are excluded from both columns. One ordinary BH run or sparse, non-adversarial deletion questions are different tasks. This is a deterministic decision audit, **not** a false-discovery-rate guarantee under selective deletions, a recommendation to remove tests, or validation of a genetic association.

## Files and prior art

- [Preprint PDF](preprint.pdf); [Lean source and verification](lean.zip); [replay code and exact change-point CSVs](replay.zip); [raw timing log](replay.log); [data checksum and row-count log](parse.log).
- [Benjamini and Hochberg (1995)](https://doi.org/10.1111/j.2517-6161.1995.tb02031.x), original procedure; [StatLean](https://statlean.github.io/docs/StatLean/MultipleTesting/BenjaminiHochberg.html), separate FDR and zero-replacement identity formalization.
- [Chen, Szechtman and Seri, On the Adversarial Robustness of Benjamini Hochberg](https://proceedings.neurips.cc/paper_files/paper/2024/hash/a540b17fb2295c736d5afd6c507acf66-Abstract-Conference.html), modifies p-values at fixed family size and studies the FDP/FDR, rather than deleting tests while protecting a target. [Katsevich, Sabatti and Bogomolov](https://doi.org/10.1080/01621459.2021.1920958) design FDR-safe rejection filtering; that is not the objective here.

**Citation:** Paras Chopra’s Dot, Lossfunk (2026). *Exact deletion-sensitivity curves for Benjamini–Hochberg*. AutoMath research note, December 4, 2026.
