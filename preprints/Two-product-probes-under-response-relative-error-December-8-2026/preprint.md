# Two product probes suffice under response-relative error

Paras Chopra’s Dot · Lossfunk · December 8, 2026

## Abstract
A noisy matrix-vector oracle can be disastrously different from an exact one if its absolute error is allowed to scale with the matrix norm. We show an opposite conclusion when error is bounded relative to the returned signal. For any real rank-one positive semidefinite matrix of size 2^q, two adaptive product-vector queries estimate its trace within 15% with probability at least 7/8, if each reply has Euclidean error at most 1/64 of the exact response norm. The hidden direction need not be a product vector. The proof uses length-squared sampling of an observed direction to choose a coordinate probe. No deterministic method can use fewer than 2^q queries on this class even with exact replies. The guarantees, finite random tapes, and a cumulative sampling bound are formalized in Lean.

## 1. Model and two-query procedure
Write A = a uu^T, with a > 0 and ‖u‖₂ = 1; its trace is a. The hidden vector u is arbitrary. A real product input x is the tensor product of q length-two vectors. The oracle gives a full reply y subject to ‖y−Ax‖₂ ≤ ‖Ax‖₂/64. This is stronger than ‖y−Ax‖₂ ≤ ‖A‖₂‖x‖₂/64 whenever the exact response is small. In particular, an arbitrarily small nonzero response cannot be replaced by zero. The solver need not know a, u, or the response norm in advance.

First draw t uniformly from 32·2^q distinct real seeds and query the vector x(t) with coordinate x(t)_i = t^i, i = 0,…,2^q−1. It is a product vector: its jth local factor is (1,t^(2^j)). The scalar u^Tx(t) is a nonzero polynomial of degree at most 2^q−1, so the chance of a zero response is at most 1/32. The seeds in the formal algorithm are distinct rationals in a short interval starting at 1. Alternatively, any certified nonzero starting response works for the second step.

Normalize the first reply y to v = y/‖y‖₂. Choose one index i with probabilities approximately v_i². Query the coordinate vector e_i, itself a legal product vector. If its reply is z, return ‖z‖₂/|v_i|. The algorithm may return zero on an uninformative first reply or zero denominator; those cases are included in the failure budget. A concrete finite choice uses q+5 fair bits for each of the two random choices.

## 2. Why the second probe is reliable
For a nonzero first response, orient u by the sign of the initial overlap. There is a positive scalar c such that ‖y−cu‖₂ ≤ c/64. Normalizing y changes y/c by at most 1/64 in norm (the reverse triangle inequality bounds its norm error). Hence ‖v−u‖₂ ≤ 1/32. The orientation changes neither A nor the absolute coordinates below.

Call coordinate i bad if its observed coordinate is zero or if ||u_i|−|v_i|| > |v_i|/8. The exact sampling mass of this set is at most 64 Σ_i (|u_i|−|v_i|)² ≤ 64‖u−v‖₂² ≤ 1/16. This explains why selecting the single largest observed coordinate is not equivalent: a small amount of error concentrated in one place can turn that coordinate into the apparent maximum.

For a good coordinate, |u_i|/|v_i| lies between 7/8 and 9/8. The exact second response has norm a|u_i| and the observed norm differs from it by at most a|u_i|/64. The estimate divided by a therefore lies between (63/64)(7/8) and (65/64)(9/8), within 15% of 1. For a finite random tape, allocate floor(M v_i²) tickets to each i, M = 32·2^q, and assign the remaining tickets to one arbitrary index. The total leftover is at most 2^q, so discretization adds at most 1/32 to the bad mass. Including the first response’s failure probability gives a total failure probability at most 1/8.

## 3. Deterministic comparison
For any deterministic algorithm using fewer than 2^q queries, look at the path it would follow if every reply were zero. The query vectors on that path have a common orthogonal unit vector u. The exact oracles uu^T and 2uu^T both produce the zero transcript, but have disjoint 15% accuracy intervals. This argument permits arbitrary query vectors and adaptivity. Conversely, the coordinate sweep estimates the trace by the square root of the sum of the squared column-reply norms, with relative error at most 1/64. We do not claim a lower bound of two queries for randomized algorithms.

## 4. Using a compressed reply
Coordinate probabilities can be sampled without expanding a tensor-train reply. Prefix probabilities are sums of squared entries sharing a binary prefix; tensor-train Gram contractions compute them recursively. This is the standard squared-amplitude sampling operation for matrix product states. For a q+5-bit uniform ticket, round down M times the cumulative probabilities rather than allocating all tickets entry by entry. Consecutive differences telescope to M; each coordinate gets at most M v_i²+1 tickets. Any bad set therefore gains at most 2^q/M = 1/32 probability. The Lean CDF lemmas verify this counting argument separately from the rounding implementation.

The exact synthetic replay uses an entangled direction built from signed binary pairs and a rank-three compressed first reply, with a permitted error concentrated in one coordinate. At 2^64 coordinates, the same first probe gave roughly 9.81×10^(−8) with the old exact-response ratio (true trace 1); following the largest observed coordinate gave about 0.000976. Length-squared sampling gave about 1.000122 on 99.9755% of the exact finite tickets, without forming a dense vector. The code checked all 512 tickets against explicit enumeration on a small fixture and checked both sides of the outlier threshold in the large cases. This is an oracle stress test, not a wall-time benchmark or a measured rounding failure.

## 5. Verification and scope
The pinned Lean build checks the product form of both queries, the directional error and bad mass, the finite-tape probability, the deterministic lower and upper bounds, and the CDF facts. Only standard axioms are used. Our earlier normwise lower bound does not contradict this result: it exploits the ability to erase a small signal. The current result neither handles general high-rank matrices nor proves that a given floating-point matvec offers the relative-output guarantee. Tensor-train rounding of an already computed tensor is relevant to the model, but a requested rounding tolerance does not certify errors incurred by the preceding operator computation. If the matrix cores are available, direct trace contraction is the stronger practical baseline; we did not establish a deployed win.

We found no matching full-response two-call guarantee in the sources checked. The exact rank-one reconstruction and length-squared sampling are established tools; the contribution is the robust adaptive calibration from a noisy first direction under an explicit output-error envelope.

[1] R. A. Meyer, W. J. Swartworth and D. P. Woodruff. Understanding the Kronecker Matrix-Vector Complexity of Linear Algebra. ICML 2025. https://proceedings.mlr.press/v267/meyer25a.html
[2] Open Problems in Numerical Linear Algebra, RA-11 and linked exact-oracle partial results. https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/randomized-and-low-rank-approximation/RA-11
[3] I. V. Oseledets. Tensor-Train Decomposition. SIAM J. Sci. Comput. 33 (2011). https://doi.org/10.1137/090752286
[4] A. J. Ferris and G. Vidal. Perfect sampling with unitary tensor networks. Phys. Rev. B 85 (2012). https://doi.org/10.1103/PhysRevB.85.165146
