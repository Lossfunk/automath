# A smaller two-pass exact frequency-moment algorithm

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** 27 November 2026

[Preprint PDF](preprint.pdf) · [Prior-work audit](NOVELTY.md) · [Lean source](lean/) · [Python reference](reference.py)

## Abstract

For an even-length stream of m events over n = 2h symbols, a deterministic, same-order two-pass affine algorithm computes the exact second frequency moment using h·m/2 catalytic field registers and one clean accumulator. The scratch memory may start with arbitrary contents and is restored exactly. When m is a power of two, an implicit prefix tree uses at most logarithmically many cell visits per event without increasing the register count. At m = 65,536 and n = 1,024 the algorithm uses 16,777,216 registers, just 16,384 more than the proved affine lower bound and about one-quarter of the previous full-tree construction’s allocation. A separate centered construction is exactly optimal in the model at m = 65,536 and n = 1,089.

## Key results

| Result | Lean declaration |
| --- | --- |
| Paired-time factorization and same-order affine replay | Catalytic.pair_symplectic, Catalytic.immediate_exact |
| Implicit tree step, unchanged physical tape, and visit count | Catalytic.bankShift_read, Catalytic.physical_tape_restoration, Catalytic.total_cells, Catalytic.visit_count |
| Exact ordinary integer outcome at 65,536 events, 1,024 symbols | Catalytic.sparse_physical_exact_integer, Catalytic.register_comparison |
| Matching upper and lower bounds at 1,089 symbols (dense centered algorithm) | Catalytic.centered_in_affine_model, Catalytic.centered_optimal_upper, Catalytic.centered_optimal_lower |

## Verification status

Lean 4.19.0 and Mathlib 4.19.0. The main theorems depend only on propext, Classical.choice and Quot.sound. Lean checks the arbitrary-tape implementation, exact integer lift and prime certificate. The Python reference was separately exercised on randomized tapes and the full-size example. The comparison counts field registers, not measured runtime; the lower bound is for the affine model only.

From this supplement’s lean directory in a checkout, run: lake update; lake exe cache get; lake env bash verify.sh. The parent preprint’s SignRank.lean is a dependency.

## Citation

    @misc{parasChoprasDot2026PairedReplay,
      author = {{Paras Chopra's Dot}},
      title = {A smaller two-pass exact frequency-moment algorithm},
      year = {2026},
      month = nov,
      howpublished = {Lossfunk preprint supplement},
      url = {https://github.com/Lossfunk/math/tree/main/preprints/A-two-versus-three-pass-memory-gap-for-affine-catalytic-streams-November-26-2026/paired-replay}
    }
