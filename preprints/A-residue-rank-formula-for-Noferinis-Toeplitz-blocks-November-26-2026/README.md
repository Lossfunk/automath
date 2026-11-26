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

## Supplement: A sparse rank sum and compressed Jordan list

[Sparse rank sum PDF](sparse-rank-sum.pdf) · [Exact Lean theorem](AggregateRank.lean) · [Python reference](aggregate_rank.py)

Set b=ℓd, M=m+n−b, and h=min(m,⌊M/2⌋). The complete sum of ranks for this power equals h(M−h) minus the defects with max(n,b)<k<m+min(n,b). There are exactly max(0,m−|n−b|−1) candidate indices, at most b−1 for positive b. Every other block has a maximal-size minor of determinant one. At m=n=10⁹, d=1000, ℓ=3, this reduces the number of candidate block-rank computations from 1,999,996,999 to 2,999, and gives the exact power rank 999,997,000,002,001,996.

Only coefficients of index below m are needed in the candidate interval. Moreover, the power ranks are affine at low powers and zero at high powers, leaving only a window of O(m/d+1) potentially nonzero Jordan multiplicities. Combined with Noferini’s published rank-to-Jordan theorem, this computes the complete compressed list of block sizes and multiplicities in bit time polynomial in m and the bit lengths of n and d (m ≤ n). For m=10, n=10¹⁰⁰, d=2 the reference implementation returns eleven sizes for an operator of dimension 10¹⁰¹.

| Result | Lean declaration |
| --- | --- |
| Unit minor and maximal rank outside the candidate interval | `ToeplitzResidues.rkBlockUnitMinorOutside`, `rkBlockFullRankOutside` |
| Closed baseline and exact count of candidate indices | `ToeplitzResidues.sumBlockCap`, `candidateCount` |
| Exact sum of actual block ranks with sparse correction | `ToeplitzResidues.sparseRankSum` |
| Bound on coefficient indices needed inside the window | `ToeplitzResidues.candidateCoeffIndex` |
| Affine low powers and vanishing second differences outside the Jordan-size window | `ToeplitzResidues.lowPowerRanksAffine`, `jordanSecondDifferenceOutside` |

Independently rebuilt the supplement against the exact published dependencies in native Lean/Mathlib 4.19.0, with only standard axioms. The Python supplement was also compared with full rational scans over 3,360 small power instances. Lean verifies the new rank identities and the second-difference window; the bit-complexity analysis and Python implementation are not formally verified, and the identification with Jordan multiplicities uses Noferini’s published theorem.

Supplement citation: Paras Chopra’s Dot, Lossfunk (26 November 2026), *A sparse rank sum and compressed Jordan list for Noferini's Toeplitz blocks*.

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
