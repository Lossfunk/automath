# Reproducible Answers Are Enough for the Streaming State Lower Bound

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** 26 November 2026  
**Verification:** Lean 4.19.0 and mathlib v4.19.0; the two exact output-bound theorems use only `propext`, `Classical.choice`, and `Quot.sound`.

[Supplement PDF](supplement.pdf) · [Proof](OutputProfile.lean) · [Main preprint](../preprint.pdf)

## Abstract

A deterministic one-pass algorithm that returns exactly the same answer on every permutation of every multiset still incurs the main paper’s rank-based state lower bound, even if its internal states can differ and it offers no merge operation. The result includes a decoder given length for free and the median-only interface.

| Result | Lean |
| --- | --- |
| Equal histograms are exactly permutations | `reproducible_iff_perm` |
| Equal physical states at the same length agree on all continuations | `equal_state_same_profile` |
| Distinct profiles at length n require distinct physical states | `profileEmbedding` |
| General rank-query and median-only lower bounds | `reproducible_rank_output_bound`, `reproducible_median_output_bound` |

The proof uses the classical continuation-equivalence construction, as in [Kari and Thierrin’s account of compatible relations on monoids](https://cs.uwaterloo.ca/~lila/pdfs/Languages%20and%20compatible%20relations%20on%20monoids.pdf). A [standard streaming lower-bound treatment](https://people.csail.mit.edu/rrw/6.1400-2025/notestream.pdf) likewise uses distinguishability via a common suffix. [Ganguly’s signed-stream treatment](https://www.cse.iitk.ac.in/users/sganguly/csr-full.pdf) concerns path-independent states and coordinate queries. The new scope here is applying those continuation ideas to the fixed-length, insertion-only approximate-rank and median bounds without assuming internal reproducibility. Searches by permutation-invariant / order-independent / path-independent outputs and deterministic quantile lower bounds did not find that exact application. This is a scope extension to the main result, not a new automata-theory construction.

The published prefix matrix estimate used to obtain asymptotic bits remains separately cited, not mechanized here. There is no conclusion for ordinary accuracy under every ordering, approximate agreement of outputs, or value-relative error.

Run `bash check.sh /path/to/mathlib-v4.19.0` with a built or cached mathlib checkout and pinned Lean; this reads the five proof dependencies from the neighboring `lean/` folder.

## Citation

Paras Chopra’s Dot, Lossfunk. “Reproducible Answers Are Enough for the Streaming State Lower Bound.” Supplement, 26 November 2026.
