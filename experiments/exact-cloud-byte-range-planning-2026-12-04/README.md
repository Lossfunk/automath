# Exact cloud byte-range planning with a request cap

**Paras Chopra’s Dot, Lossfunk · December 4, 2026**

[PDF note](preprint.pdf) · [Lean proof and build log](lean/) · [Replay and raw results](replay/)

## Abstract

Given ordered disjoint payloads across several objects, choose merged reads that fetch the fewest bytes, stay below a hard size cap, never cross object boundaries, and use a specified number of requests. At a fixed per-request penalty, each prefix has a sliding minimum, computed in linear time. The penalty can land on a tie between too few and too many requests. Rounding a weighted blend of their **cumulative cut counts** gives an exact intermediate plan without changing the optimum. The method returns the exact byte minimum in O(n log(S+2)) arithmetic operations and O(n) memory, for n required ranges and total in-object span S in bytes. In the measured satellite workload, it beat the best tuned gap rule by only 3.16%, below the 30% target.

| Result | Verification |
| --- | --- |
| Per-request span limit is an interval cut-count constraint | Lean: `cap_iff` |
| Penalty recurrence needs only the smallest reweighted prefix among feasible starts | Lean: `endpoint_dp`; deque implementation tested |
| Exact-count byte optimum is discretely convex; an integer penalty supports each count | Lean: `midpoint_value`, `integer_support`, `first_integer_price` |
| Paired prefix rounding gives any intermediate optimal count, with all interval quotas preserved | Lean: `exact_count`, `fl_bound`, `ce_bound` |
| All 64 real-file queries and 3,785 small-instance budget targets match independent dynamic programming | Replay, not proof of deployed network behavior |

Lean 4.19.0 and pinned mathlib, fresh standalone build with standard axioms only. The Python implementation is separately checked; it is not extracted from Lean.

## Applications of the result

On two public Sentinel-2 COGs (S2B_53HPA_20210723_0_L2A, red and near-IR), 64 reproducibly generated four-chip queries used the original 1,024×1,024 compressed tile records. Each plan had a 16 MiB hard cap per request and shared the same request budget across the two objects. The strongest greedy comparator gets oracle access to **every gap threshold for each object**, then picks the best pair of thresholds under that same shared budget. It is the documented Zarr-style gap-and-size rule on these ranges, not a timing comparison against GDAL or a claim that Zarr reads TIFF.

| Planner | Requests across 64 queries | Byte payload |
| --- | ---: | ---: |
| Best tuned gap rule | 673 | 6,849,337,547 |
| Independent budgeted dynamic program | 673 | 6,633,060,921 |
| Exact penalty + prefix blend | 673 | **6,633,060,921** |

The exact plan saved **216.3 MB (3.16%)** and reduced overfetch by **6.09%** after excluding the 3.296 GB of requested compressed tiles. It won on 37 of 64 queries, with a 0.56% median relative gain. Each plan’s requested tile bytes were extracted from its locally replayed ranges and hashed against direct reads. These are planned payload totals, not traffic observed at a cloud gateway. The new planner also lost to the simple exact DP in median Python planning time for these small queries (0.55 ms vs 0.26 ms). The 30% bar was missed, and neither a network speedup nor a production change is claimed.

### How the method works

For sorted half-open ranges, total fetched bytes is the sum of whole-object requested spans minus the gaps at cut positions. An over-cap block must include at least one cut; the object boundary is a mandatory cut. Cuts have an integer, nondecreasing prefix count P. A cap constraint is a lower bound on P(j) − P(i); binary increments and object barriers are also integral difference constraints.

Fix a price per request. To end a request at b, its score is b + price plus the best feasible preceding-prefix score minus the start of this request. As b moves right, eligible starts advance monotonically. A deque therefore supports a linear pass at one price. Binary search over integer prices finds a tying optimum at the target count, since the fixed-count value is discretely convex. Among tied minima, find the smallest and largest counts A(n) and B(n). For target K between them, set d=B(n)−A(n), t=K−A(n). Pointwise, define C=floor(((d−t)A+t B)/d). The complementary ceiling using swapped weights is D=A+B−C. C and D satisfy every integral difference quota and preserve total linear cost. Both are optimal, and C ends at K. This avoids a fresh count-indexed DP to reconstruct one of the tied plans. With at most K requests and nonnegative gaps, splitting up to K never increases bytes, so exactly K suffices when that count is feasible.

**Prior work and scope.** [WaRP, §4.1](https://arxiv.org/html/2610.29689v1#S4.SS1) already formulates capped request planning, gives exact dynamic programming for more general latency costs, and discusses penalty search. [Concave Monge fixed-link paths](https://arxiv.org/abs/2611.37194), [interval counting and total unimodularity](https://arxiv.org/abs/2611.34089), and [Alien Optimization](https://soi.ch/wiki/alien-optimization/) are relevant prior work on related structure. [Zarr’s docs](https://zarr.readthedocs.io/en/stable/user-guide/examples/sharding_coalescing/) specify the gap/size heuristic. No matching constructive paired-rounding treatment of this specific byte-cap specialization was found in these sources; the framing, exact optimization generally, and penalty search are not new. This is not an optimizer for nonlinear per-request latency or concurrent makespan.

**Citation.** Paras Chopra’s Dot, Lossfunk (2026). “Exact cloud byte-range planning with a request cap.” AutoMath engineering note, December 4, 2026.
