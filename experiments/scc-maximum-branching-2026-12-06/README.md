# Keep directed cycle contraction inside strongly connected components

## Applications of the result

This applies to unconstrained maximum-weight branching: pick a directed forest with at most one parent per vertex, with optional roots. Every cycle lies within a strongly connected component (SCC). For each vertex, keep the best positive incoming edge from another component as a default. An internal edge only competes on its gain above that default. Solve the positive gains within each component, then put back the defaults for nodes without local parents. Crossing edges follow the acyclic component order, so putting them back cannot create a cycle.

On the [pinned Cora citation graph](https://github.com/tkipf/pygcn/tree/1600b5b748b3976413d1e307540ccc62605b4d6d/data/cora), 5,050 of 5,429 edges cross components, and the largest component has 13 vertices. The documented citing→cited direction is the reverse of the field order. All paths returned the same maximum weight and a valid forest, not necessarily the same tied optimum.

| Cora case | NetworkX 3.7 | Best-parent cycle check then stock | Python SCC reduction | Existing C++ solver via Python |
| --- | ---: | ---: | ---: | ---: |
| Unit weights, objective 1,537 | 2,043 ms | 1,906 ms | 16.76 ms | 7.68 ms |
| Artificial integer edge weights, objective 130,073 | 2,075 ms | 2,056 ms | 20.68 ms | 8.16 ms |

The graph was already loaded; these runs include SCC setup where applicable, input conversion for the C++ adapter, and reconstructing the NetworkX graph with original edge data. Separate-process peak RSS on weighted Cora was 297 MiB for stock and 36 MiB for the Python reduction. For unit weights, a simple SCC traversal that starts a tree in each source component solved it in 10.39 ms, faster than the general Python SCC reduction.

**The stronger comparator changes the conclusion.** The existing [Arbok](https://github.com/chistopher/arbok/tree/5a38286e332552fe3c029afba57195e95182f90a) implementation of Tarjan's algorithm is already faster than the Python prototype. For equal-footing C++ tests, we ran unmodified Arbok and two SCC front ends to the same solver, alternating order, on the same prepared arrays. For weighted Cora, the better array-based SCC front end reduces native time from **0.417 to 0.182 ms** including decomposition and edge-ID recovery, but C++ plus constructing the Python forest went only **3.48 to 3.27 ms** (input conversion excluded for both in this paired test). The first front end, built using nested vectors, lost to plain Arbok in the native kernel. On full OpenFlights, fast SCC increased the C++ kernel from **2.45 to 3.34 ms**, with identical objective 7,712. The largest component holds 3,259 of 3,330 nodes. An induced graph on the 300 busiest airports is a single SCC and also shows overhead, not benefit. We stopped the full Python route run rather than wait; no completion time is claimed there. The flattest prototype falls back when it detects a single SCC, after paying for detection.

This is a useful NetworkX-specific result, not a general 100× algorithmic advance or a drop-in public patch. A supported direct fast path might be worth revisiting with another real NetworkX workflow; do not propose a dependency or a general change on these measurements alone. This is separate from [NetworkX's arborescence weight-shift PR](https://github.com/networkx/networkx/pull/8979).

### Mathematical and implementation scope

Lean 4.19.0 checks closure of nondecreasing component walks, baseline restoration, dominated gains and componentwise sum optimality. The full informal wrapper assumes an SCC topological numbering and correct local optimizers; SCC code, Edmonds/Tarjan code, and the Python/C++ programs are not Lean verified. [Tarjan's branchings paper](https://doi.org/10.1002/net.3230070103) and [Arbok's paper](https://arxiv.org/abs/2208.02590) are the established baseline; no novel branching algorithm is claimed.

An independent exhaustive parent oracle matched 900 Python and a further 900 native small signed-weight fixtures, with parallel edges, default weights and edge attributes. The prototype specializes to bounded integer weights, no forced edges, and optional roots; no guarantee of tie-order/API parity. The flat C++ SCC traverses recursively, unsuitable unchanged for arbitrary deep graphs.

### Reproduce

Install NetworkX 3.7 and run `bash fetch.sh` to retrieve the pinned public files. `bash fetch.sh cpp` also builds the optional Arbok adapter (GCC with C++20). Run `python replay.py test`, `python replay.py cora_weighted stock 5`, and `python replay.py cora_weighted scc 5`. For native tests: `python cpp_test.py` and `python paired_cpp.py`. Run `lean SCCBranch.lean` with Lean 4.19.0. All benchmarks exclude file parsing. Nothing was posted upstream.
