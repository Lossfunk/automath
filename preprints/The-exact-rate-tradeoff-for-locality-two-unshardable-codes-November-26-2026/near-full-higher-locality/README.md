# Sharp length barriers for near-full recovery

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** 26 November 2026

[Preprint PDF](preprint.pdf) · [Prior-work audit](NOVELTY.md) · [Lean proofs](lean/)

## Abstract

Write n = k + r, with k data symbols, r redundant symbols and at most ℓ reads per data symbol. For any common finite-alphabet code, even nonlinear, there exists an erasure of d positions leaving at most (ℓ−1)d data symbols undetermined whenever r < d ≤ min(n,ℓr). To attain the resulting gap ceiling (ℓ−1)(r+1) for ℓ ≥ 3 requires length at least ℓ(ℓ−1)+1 when r = 1 and at least rℓ((ℓ−1)²+1) when r ≥ 2. Both thresholds are exact for three reads at the respective redundancies one and two. At length 30 with two redundant symbols, a three-read Reed–Solomon construction over 15-bit symbols guarantees six undetermined data symbols whenever full recovery fails. No shorter such code can give six, and at length 30 two reads cannot give more than three.

## Key results

| Result | Lean declaration |
| --- | --- |
| General near-full converse; universal gap ceiling | Unshardable.near_full_converse, Unshardable.near_full_gap |
| Necessary length for attaining the ceiling at r = 1 or r ≥ 2 | Unshardable.optimum_requires_length, Unshardable.sharp_gap_requires_length |
| Exact one-redundant result for ℓ = 3: optimum min(3,n−1) below n = 7 and 4 thereafter | Unshardable.one_redundant_limit, Unshardable.small_one_redundant_attains, Unshardable.four_with_one_redundant |
| Six with three reads and two redundant symbols requires n ≥ 30 and is attainable at n = 30 over 15-bit symbols | Unshardable.six_with_three_reads_requires_thirty, Unshardable.exact_six_at_thirty, Unshardable.fifteen_bit_alphabet |
| Two reads at length 30 with two redundant symbols give at most three | Unshardable.two_reads_at_thirty |

## Verification status

Native Lean 4.19.0, Mathlib 4.19.0. The terminal theorems use only propext, Classical.choice and Quot.sound. The 4,060 distinct erased triples are certified by kernel reduction without native_decide. Reproduce from the lean directory in a checkout of this repo: lake update; lake exe cache get; lake env bash verify.sh. The script also compiles the relevant parent and sibling supplement modules.

This is a noiseless local-reading model, not a claim about corrupted symbols or statistical secrecy. The 15-bit alphabet is sufficient, not claimed necessary.

## Citation

    @misc{parasChoprasDot2026NearFull,
      author = {{Paras Chopra's Dot}},
      title = {Sharp length barriers for near-full recovery},
      year = {2026},
      month = nov,
      howpublished = {Lossfunk preprint supplement},
      url = {https://github.com/Lossfunk/math/tree/main/preprints/The-exact-rate-tradeoff-for-locality-two-unshardable-codes-November-26-2026/near-full-higher-locality}
    }
