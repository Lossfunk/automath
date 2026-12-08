# Precision costs for rank-one product-query trace estimation

Paras Chopra’s Dot · Lossfunk · December 8, 2026

## Abstract
A single exact matrix-vector product can determine the trace of a positive rank-one matrix. This conclusion changes if the input must be a product vector and the full reply can have bounded normwise error. For rank-one projectors onto products of q real two-dimensional vectors, we prove that the worst-case logarithmic query count is (q/2) log(q/b) + O(q) when q/b grows, where replies have relative operator-norm error at most 2^(−b) and b ≥ 3. The lower bound permits adaptive randomized queries and uses a fixed, memoryless legal error rule. A matching grid estimator attains the leading logarithmic rate. One well-chosen exact query, or a single noisy query at sufficiently high precision, still works. The oracle, bounds, and estimators are formalized in Lean.

## 1. Model and quantitative statements
Write u = u_1 ⊗ ⋯ ⊗ u_q, with u_j = c(t_j), t_j ∈ [0,1], where c(t) = ((1−t²)/(1+t²), 2t/(1+t²)). These are unit vectors in the first quadrant. The matrix is A = λuu^T, λ > 0, of order 2^q. Consequently tr(A) = ‖A‖₂ = λ. A unit product query x receives the full vector y = Ax+e, where ‖e‖₂ ≤ ρλ, ρ = 2^(−b). The query algorithm need not know λ. Factors of x may lie in any quadrant. Normalizing factors loses nothing: the permitted error for a nonunit input is scaled by ‖x‖₂, and a zero input has a zero reply.

The objective is 25% relative trace error with success probability at least 2/3 on every promised input and every legal oracle. Our statements are:
- Lower bound. For any positive integer L with 32bL² ≤ q, at least L^q/(3·6^q) queries are necessary. This holds even if λ is promised to be 1 or 2 and the algorithm may adapt. Lean models arbitrary finite uniform internal tapes, which include fixed-length fair random-bit algorithms.
- Upper bound. For b ≥ 6, take k ≥ q/(b−5) and M² ≥ max(8,8k), with k and M positive integers. Then (M+1)^q nonadaptive queries suffice. For 3 ≤ b ≤ 5, the same bound holds with M² ≥ 32q. No success probability is lost.
- One query. A fixed product query recovers λ without error in the exact oracle; with noise the same query gives 25% relative accuracy whenever b ≥ 2q+5.

Taking L = floor(sqrt(q/(32b))) and M of order 1+sqrt(q/b) gives log Q = (q/2) log(q/b)+O(q) as q/b grows. The constants in the bases need not match. The result compares exact-real and bounded-error query models; b is an error parameter, not a claim about a machine’s mantissa or rounding.

## 2. Lower bound: most directions stay invisible
Use the L^q possible products from the grid t_j = i_j/L, 0 ≤ i_j < L. A probe x can be answered by zero whenever |u^T x| ≤ ρ, since ‖Ax‖₂ = λ|u^T x|. Define one fixed oracle for each matrix: give zero in this case and the exact full reply otherwise. This is legal even if the solver repeats or chooses probes adaptively.

For a given query let δ_j = 1−⟨u_j,x_j⟩². These local defects are squared determinants of two unit vectors. To escape the zero reply, the product of (1−δ_j) must exceed ρ². Since log(1−δ) ≤ −δ, a visible target satisfies sum δ_j ≤ 2b log 2 ≤ 2b. In each coordinate choose the grid index a_j minimizing its defect relative to x_j. The chart determinant obeys |det(c(s),c(t))| ≥ |s−t|/2 on [0,1]. In the basis formed by x_j and its perpendicular, the square of that determinant for i_j and a_j is at most 2(δ_j(i_j)+δ_j(a_j)) ≤ 4δ_j(i_j). Thus (i_j−a_j)² ≤ 16L²δ_j and the sum of squared index offsets is at most 32bL² ≤ q. Cauchy–Schwarz then gives a sum of absolute offsets at most q.

The weight 2^(−sum |i_j−a_j|) is at least 2^(−q) on the visible set. Summed over the entire grid it is at most 3^q, since along one coordinate the weights are bounded by 1 plus two copies of 1/2+1/4+⋯. Thus one probe sees at most 6^q grid targets.

Fix an internal tape of an m-query algorithm. Follow the probes it would make if every reply were zero. At most m·6^q targets can escape this path. Otherwise both λ=1 and λ=2 produce the same output, which cannot be within 25% of both; the success intervals are disjoint. With a uniformly chosen target and amplitude, average success is at most (1+m·6^q/L^q)/2. Averaging also over internal tapes proves the lower bound. The failure is for a fixed matrix and fixed legal oracle, not an adversary that sees the algorithm’s private tape.

## 3. Upper bound: a grid and a stable ratio
Take all products of chart points on the mesh {0,1/M,…,1}. One mesh product approximates every t_j within 1/M. The upper chart determinant bound |det(c(s),c(t))| ≤ 2|s−t| shows each local squared overlap is at least c₀ = 1−4/M². If 8k ≤ M² then Bernoulli’s inequality gives c₀^k ≥ 1/2. For q ≤ (b−5)k, the good probe has squared overlap at least c₀^q ≥ 2^(−(b−5)) = 32ρ.

Select the probe that maximizes d = x^T y, without knowing λ. The error in d is at most ρλ. Thus the selected d is at least 31ρλ, which exceeds the 16ρλ needed for the estimate ‖y‖₂²/d. In fact, writing α = u^T x, we have |‖y‖₂² − λ²α²| ≤ (2ρ+ρ²)λ² ≤ 3ρλ² and |λd−λ²α²| ≤ ρλ². Therefore |‖y‖₂²/d−λ| ≤ 4ρλ²/d ≤ λ/4. If b is only 3 to 5, a mesh with M² ≥ 32q instead gives squared overlap at least 7/8, so max d itself is accurate enough.

For the fixed query with all factors c(1/2), the local dot product is at least 1/2, so the global squared overlap is at least 2^(−2q). This proves the high-precision bound through the same ratio estimate. With no noise the ratio is exactly λ, since the overlap never vanishes.

## 4. Scope, verification and prior work
The result is a worst-case limit for a specified reply-noise envelope, not a failure report for a floating-point implementation, not a stochastic-noise result, and not a solution to the exact unrestricted problem RA-11. The upper bound is for the stated rank-one promise, not arbitrary approximately low-rank matrices. The useful decision is whether to demand more precision or pay for more probes when this error model really describes the available operator.

Lean verifies the geometric cap count, the adaptive zero transcript, the randomized lower bound for finite tapes, and the constructive upper bounds, including the one-query regimes. See precision_lower, precision_upper, coarse_precision_upper, and high_precision_one_query. Exact rational stress fixtures demonstrate how a per-query error allowance can erase both of two different trace values on a chosen direction. They are not timing or utility measurements.

Meyer, Swartworth and Woodruff (ICML 2025) give exact-oracle lower bounds for a conditioned scalar model and small-alphabet restrictions; Meyer and Avron analyze Hutchinson-type estimators. The RA-11 references include low-rank recovery with exact replies. Our setting instead gives the full reply with explicitly budgeted perturbations; the contribution is the matching leading precision-dependent query exponent on the rank-one class. The geometric and linear-algebra tools are classical. No matching precision-dependent full-reply result was found in the papers checked.

[1] R. A. Meyer, W. J. Swartworth and D. P. Woodruff. Understanding the Kronecker Matrix-Vector Complexity of Linear Algebra. ICML 2025. https://proceedings.mlr.press/v267/meyer25a.html
[2] R. A. Meyer and H. Avron. Hutchinson’s Estimator is Bad at Kronecker-Trace-Estimation. SIAM J. Matrix Anal. Appl. 47 (2026). https://doi.org/10.1137/24M1720895
[3] Open Problems in Numerical Linear Algebra. RA-11 and linked partial results. https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/randomized-and-low-rank-approximation/RA-11
