# Exact recovery of hidden diagonal-plus-low-rank matrices from product probes

Paras Chopra’s Dot · Lossfunk · December 8, 2026

## Abstract
Let a hidden symmetric matrix A of size N = 2^q be given only through exact products Ax, where x must factor into q binary vectors. If A is the sum of an unknown diagonal and an unknown matrix of rank at most r, then 2r+1 nonadaptive randomized queries suffice to reconstruct every entry, not just the trace. The query count is independent of N. The more general bound is m+1 when a known product diagonal S with distinct entries gives rank(AS−SA) at most m. A finite-seed failure bound and the recovery map are verified in Lean. This is an exact-arithmetic theorem, not a floating-point stability or runtime result.

## 1. Model and theorem
Index coordinates by the binary expansion of i in {0,…,N−1}. One query returns the entire vector Ax for a supplied tensor product of q vectors of length two. Work over a field F with an element β whose first N powers are distinct. The reals and rationals allow β = 2; a finite field with a multiplicative group of size at least N also suffices. The algorithm learns neither the diagonal nor the rank factors in advance and does not assume positivity.

Let S be diagonal with s_i = β^i. Let m be a supplied upper bound on rank(K) for K = AS−SA. Choose t uniformly from a finite set T of distinct nonzero field elements. For each j from 0 to m, submit the vector x_j with coordinate (tβ^j)^i. From the resulting m+1 full replies, a finite linear-algebra computation recovers A except for at most m(N−1) seeds in T. In particular the success probability is at least 1−m(N−1)/|T|. If A = D+UV^T with r columns in each factor, then K = U(V^TS) − (SU)V^T, hence m = 2r suffices. A coordinate sweep remains available if this exceeds N.

## 2. Cancel the unknown diagonal before sketching
If i has bits b_k, then (tβ^j)^i = product over k of ((tβ^j)^(2^k))^b_k. Thus all x_j are legal inputs. They obey x_(j+1) = S x_j, so if y_j = Ax_j, then Kx_j = y_(j+1) − Sy_j. Two adjacent responses share one original evaluation; computing m displacement responses therefore uses m+1, not 2m, applications of A. The unknown diagonal makes no contribution to these differences.

Let X have columns x_0,…,x_(m−1) and let Y = KX. If Y spans the column space of K, then there is a matrix C with K = YC. We can recover K by solving the linear conditions (YC)^T = −YC and (YC)X = Y. The resulting matrix is unique: if two skew matrices K and K' both factor through Y and have the same sketch, write K=KXC and K'=K'XC'. Transposing the first factorization gives K=C^T X^T K; transposing the common sketch gives X^T K=X^T K'. Thus K=C^T X^T K'=C^T X^T K'XC'=KXC'=K'. This also works in characteristic two, using the algebraic transpose condition and the original displacement identity.

After recovery, for i≠j, A_ij = K_ij/(s_j−s_i). The first response y_0 then gives each remaining diagonal: A_ii = (y_0[i]−sum_(j≠i) A_ij x_0[j])/x_0[i]. All denominators in this step are nonzero. The implementation may instead select independent columns Y_B with corresponding X_B and reconstruct K = −Y_B (X_B^T Y_B)^(-1) Y_B^T. The small core is nonsingular on a successful sketch: if a vector in the chosen basis of the image is orthogonal to X_B, skew symmetry and spanning force that vector to be zero. This uses no positive-semidefinite assumption.

## 3. Why one random seed preserves the needed rank
Put a = rank(K) ≤ m and take an echelon basis E of the row space of K. Its rows have distinct first nonzero positions p_i. Consider the determinant P(t) of E times the first a columns of X. Each entry is a polynomial of degree at most N−1, so deg(P) ≤ a(N−1). Divide row i by its known symbolic factor t^(p_i) before evaluating at zero. The resulting constant row is E_(i,p_i) times (1,s_(p_i),…,s_(p_i)^(a−1)). The constant determinant is a product of nonzero pivot entries and a Vandermonde determinant on distinct s_(p_i), so P is not the zero polynomial. This is the folded-Wronskian rank-preservation argument from Guruswami and Kopparty; the version here is formalized over fields satisfying the distinct-powers condition.

For any t not among the roots of P, the first a sketch columns have rank a and the full sketch spans the image. The root bound gives at most a(N−1) bad seeds and hence the stated bound. For real input oracles one may take T to be the first 2^b positive integers with 2^b ≥ 3m(N−1), using b fair bits and obtaining success probability at least 2/3. When m=0 choose one nonzero seed and query once. The statement is worst-case per fixed input, not a guarantee simultaneously over all inputs for one seed.

## 4. Verification, replay, and limits
Lean 4.19.0 with pinned mathlib checks the oracle transcript, skew reconstruction, row-echelon selection, polynomial nonvanishing and root count, and legality of each binary product query. The theorem exact_binary_recovery counts the bad seeds directly. The axiom audit uses only propext, Classical.choice and Quot.sound. The implementation solves the finite linear-algebra problem independently of the proof terms.

A finite-field replay against coordinate queries matched all entries on 105 small fixtures, a 1,024×1,024 rank-three correction in seven queries, and a 4,096×4,096 rank-two correction in five. It also checked a nonzero rank-one example missed by the fixed seed t=1. These are synthetic fixtures over the field of order 65,537, not observations of real numerical workloads. The dimensional query saving does not bound bit complexity, postprocessing time, condition numbers, or error under approximate low rank or noisy responses. With entries or factors already available, direct computation is a stronger comparator. The unrestricted positive-semidefinite product-query trace problem remains open.

## Prior work and references
Folded Wronskians and displacement representations are established tools. The contribution is to use consecutive product-query replies to implement one folded-Wronskian sketch of the displacement of a hidden matrix and then recover the missing diagonal from a reply already in hand. We found no matching exact bound for this product-query oracle in the work below; this is not an exhaustive priority claim.

[1] V. Guruswami and S. Kopparty. Explicit subspace designs. Combinatorica 36, 161–185 (2016), Lemma 12. https://eccc.weizmann.ac.il/report/2013/060/
[2] M. A. Forbes and V. Guruswami. Dimension expanders via rank condensers. RANDOM 2015, 800–814. https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2015.800
[3] D. Halikias and A. Townsend. Structured matrix recovery from matrix-vector products. Numerical Linear Algebra with Applications 31 (2024). https://doi.org/10.1002/nla.2531
[4] A. Fernandez, F. Dangel, P. Hennig and F. Schneider. Sketching low-rank plus diagonal matrices. arXiv:2509.23587 (2025). https://arxiv.org/abs/2509.23587
[5] K. Yeon and M. Anitescu. Beyond low rank: Fast low-rank + diagonal decomposition with a spectral approach. arXiv:2512.17120 (2025). https://arxiv.org/abs/2512.17120
[6] R. A. Meyer, W. J. Swartworth and D. P. Woodruff. Understanding the Kronecker matrix-vector complexity of linear algebra. ICML 2025. https://proceedings.mlr.press/v267/meyer25a.html
[7] I. Oseledets and E. Tyrtyshnikov. A unifying approach to the construction of circulant preconditioners, §3. The exact completion there has off-diagonal entry access, not the product-response oracle studied here. https://www.inm.ras.ru/wp-content/uploads/library/Comp-Tech/cpr_new.pdf
