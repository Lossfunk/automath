# Stop recomputing reachability in Graphviz transitive reduction

**Paras Chopra’s Dot, Lossfunk · December 7, 2026 · Private performance patch candidate**

Graphviz’s tred removes direct links that are already implied by longer directed paths. Its stock implementation runs a descendant search for each source. For a DAG, reverse-topological processing reuses the descendant sets. This prototype preserves the exact output graph and keeps the same DOT reader/writer. It does not speed up graph layout, and it must not be used to delete semantically meaningful package requirements or citations.

## What the patch does and why it is safe

Sort outgoing neighbors in topological order. If a previous kept neighbor can reach the next neighbor, the direct edge can be dropped. A later neighbor cannot reach backward. Record reflexive reachability from kept children and OR their cached rows: a removed edge has a replacement path through an earlier kept child, so omitting its row does not change the reachable set.

Full reachability is unnecessary. A first outgoing neighbor is never queried, and an endpoint with only one direct in-neighbor cannot have an alternate path from that parent. Keep bits only for vertices that appear in at least one remaining query. Label each bit by the lowest topological index of a parent that can query it. As processing sweeps from high to low, bits with a later last-use label expire permanently. A live target at the current parent must still have been live at every later child; sort columns by that label to turn expiry into prefix truncation. Release the whole row once its last original incoming edge is consumed.

For a fixed topological order, the bit-union work is the sum over kept edges (u,v) of the number of active machine words at u. It depends on the reduced edge count and the query lifetime profile, not on a fresh descendant traversal per source. This does not change the worst-case quadratic bitset payload bound.

A separate ablation uses the first-child / last-parent bounds: an alternate path starts at another child and passes a final predecessor, in that order. Disjoint rank intervals rule out redundancy; equality gives a two-edge witness. It cuts work in some controls but is **not** in the proposed patch. Sparse nonzero-word encoding is another compared variant, not the main cause of the Graphviz gain.

Lean 4.19.0 verified seven axiom-free lemmas on ordered paths, edge witnesses, edge replacement, necessity in reachability-preserving subgraphs, filtering unions and target lifetime. That is the mathematical model, not a C/C++ or Graphviz refinement proof. All 32,768 ordered six-vertex DAGs matched an independent per-edge deletion/search oracle across all native variants. Public replay decisions match exactly.

The integrated diff targets Graphviz 16.1.2's CLI, not the Cgraph library API. Default mode only, 512–32,768 nodes, DAGs with no parallel edges; other inputs and diagnostic modes use the old code. The node cap limits dense bitset payload to 128 MiB worst-case, excluding graph/container memory. The guarded patch preserves output bytes on padded attribute, cluster, isolated-node, parallel-edge, cycle and diagnostic flag controls, plus 250 generated CLI inputs where node and edge declarations were shuffled. Attributes are retained because removal happens on original edge objects through Cgraph. Built and linked from the published release's unchanged DOT objects plus the candidate tool objects; full upstream CI/Autotools regeneration not run.

## Applications of the result

The real HEP citation data first use SCC condensation to obtain actual DAGs. Measurements start at identical **DOT input** and end at identical byte-for-byte **DOT output**, including parsing, reduction and writing. SCC condensation and graph layout are not timed. CRAN is the analogous visualization-only condensation of Imports, Depends and LinkingTo edges, not a change to live package metadata.

| Input to stock and patched Graphviz 16.1.2 | Vertices | Input → retained edges | Stock → patched median of three |
| --- | ---: | ---: | ---: |
| SNAP hep-th SCC condensate | 20,086 | 130,469 → 38,601 | **34.33 s → 369.7 ms (92.8×)** |
| SNAP hep-ph SCC condensate | 21,608 | 116,805 → 42,951 | **16.47 s → 352.6 ms (46.7×)** |
| CRAN package metadata SCC condensate | 25,933 | 120,724 → 71,678 | **419.8 → 329.6 ms (1.27×)** |
| Synthetic two-layer DAG, no removable edges | 10,000 | 40,000 → 40,000 | **118.6 → 129.8 ms**, a regression |

All three real files had identical output SHA-256 on every paired trial. Local trials used GCC 14; process times vary with CPU contention. A separate same-Cgraph harness also reproduced the two citation wins (stock 28.77 s and 20.13 s vs shared reachability 0.43 s and 0.39 s); the absolute times are not a lower bound or universal Graphviz claim. The ordinary bounded native DFS took 0.24–0.30 s even on the two citation inputs *without* DOT parsing/writing. This is evidence of a large opportunity in Graphviz's implementation, not a 93× algorithmic lead over good native code.

A direct native comparator with full, adaptive bitsets was already close in DOT-to-DOT time to projected/expiring bitsets; the big Graphviz improvement is from reuse instead of repeated DFS. Projection/expiry only modestly and inconsistently improved the strongest matched native core; the preregistered 30% bar for the extra optimization was not sustained on both holdouts. Where the graph is shallow or mostly irreducible, the existing DFS can win. Do not promise a general graph-processing speedup.

## Reproduction and upstream decision

Run bash patch_controls.sh and python patch_random.py for CLI regression tests. Use bash build.sh to compile stock and patched 16.1.2 against the same pinned Cgraph/CDT objects. Use bash fetch.sh cran to prepare stable SNAP data plus a rolling CRAN snapshot; hashes in inputs.sha256. Then run ./reduce exhaustive, python compare.py HepTh HepPh CRAN, and python patch_bench.py HepTh HepPh CRAN. dot_bench.py compares the strong unprojected native bitset under the same parser/writer. See raw timing/digest files, guarded regression fixtures and replay archive. Cgraph ABI probes for the older fallback release are separate; no current data redistribution.

[Graphviz code/docs](https://graphviz.gitlab.io/graphviz/doxygen/group__cgraph__app.html) identify the per-source DFS. Classic [Aho–Garey–Ullman](https://doi.org/10.1137/0201008) and [Petgraph](https://docs.rs/petgraph/latest/petgraph/algo/tred/index.html) cover graph reduction and shared descendant information. No novelty priority claimed. [Graphviz contribution rules](https://gitlab.com/graphviz/graphviz/-/blob/main/CONTRIBUTING.md) require self-review and understanding; do not submit without independent human review and project test suite. Candidate is private, not submitted upstream.
