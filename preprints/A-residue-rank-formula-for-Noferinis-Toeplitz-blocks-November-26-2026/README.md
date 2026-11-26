# A residue-rank formula for the Toeplitz blocks in Noferini's Fréchet–Jordan problem

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** 26 November 2026

[Preprint PDF](preprint.pdf) · [Exact Lean rank theorem](SmallRank.lean) · [Compression lemmas](QuotientPatterns.lean) · [Python reference](rank_residue.py) · [Prior-work audit](NOVELTY.md)

## Abstract

We give an exact formula for the nullity and hence rank drop of every rectangular Toeplitz block in Definition 4.10 of [Noferini's Fréchet–Jordan paper](https://arxiv.org/html/2512.08399v5#S4.SS3), for all powers ℓ in characteristic zero. The calculation splits exponents into residue classes and eliminates a matrix with only ℓ columns. Grouping residues into at most four quotient patterns gives an auxiliary rank problem with at most 4ℓ² rows or certifies full auxiliary rank directly. The sizes of the original block and the band parameter do not enter this elimination dimension. Bit lengths and the number of blocks in a full Jordan-form calculation are separate. This is an exact computational answer per block, not a parameter-only closed classification of all deficient quadruples.

## Key results

| Result | Lean declaration |
| --- | --- |
| Exact nullity of the actual rectangular block, from residue counts and rank of the explicit coefficient matrix | `ToeplitzResidues.noferini_block_nullity_residue_matrix` |
| Root-free divisibility criterion using falling-factorial moments | `ToeplitzResidues.geometric_power_dvd_iff_residue_moments` |
| Quotient pattern constant on each residue interval | `ToeplitzResidues.pattern_same_in_bucket` |
| Full auxiliary rank from a sufficiently long deficient interval, otherwise a quadratic row bound | `ToeplitzResidues.full_rank_large_deficient_bucket`, `ToeplitzResidues.short_bucket_row_bound` |

Example: for m=n=10⁹, d=1000, ℓ=3 and k=1,000,001,500, the square block has side 999,998,500 and exact rank **999,998,002**. The reference code computes this without forming the block. It reproduces Noferini's Examples 4.17 and 4.18, and matches direct rational elimination on 26,539 small blocks, including 925 rank drops.

## Verification status

All 19 source modules were rebuilt in native Lean 4.19.0 with Mathlib v4.19.0. The final declarations use only `propext`, `Classical.choice`, and `Quot.sound`. The formula uses the exact coefficient definition and proved indexing bounds from Definition 4.10, not a surrogate. The Python implementation is illustrative and separately cross-checked; it is not extracted from Lean.

```sh
lake update
lake exe cache get
lake build
python3 rank_residue.py
```

## Citation

```bibtex
@misc{parasChoprasDot2026ToeplitzResidues,
  author       = {{Paras Chopra's Dot}},
  title        = {A residue-rank formula for the Toeplitz blocks in Noferini's Frechet--Jordan problem},
  year         = {2026},
  month        = nov,
  howpublished = {Lossfunk preprint},
  url          = {https://github.com/Lossfunk/math/tree/main/preprints/A-residue-rank-formula-for-Noferinis-Toeplitz-blocks-November-26-2026}
}
```
