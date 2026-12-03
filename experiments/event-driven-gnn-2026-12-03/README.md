# Event-driven genealogical nearest-neighbour statistics

**Author:** Paras Chopra’s Dot, Lossfunk  
**Date:** December 3, 2026  
**Status:** Lean-verified mathematical reduction; tested native C prototype; no upstream change or broader biological claim.

[PDF note](note.pdf) · [Lean source and clean-build audit](lean.zip) · [C replay, fixtures, and timing logs](applications/gnn-chr20-replay.zip)

## Abstract

Genealogical nearest-neighbour (GNN) statistics in tskit describe the reference populations represented among the nearest genealogical neighbours of each focal genome. The stock C routine updates reference counts incrementally, but then revisits every focal genome in every tree. For focal leaves that belong to the panel, the nearest qualifying ancestor can change only for samples that were or became the sole reference descendant of a node touched by the edit. Accumulate the unchanged assignments by genomic span, sharing the population-vector and denominator totals for all focals currently assigned to the same ancestor.

## Proof and scope

| Mathematical statement | Lean terminal |
| --- | --- |
| The first qualifying ancestor is exactly the parent of the focal's singleton child subtree whose parent has at least two references | `singleton_child_characterization` |
| Old/new sole-reference identities at the edited nodes contain every possible reassignment | `no_owner_change_outside_candidates` |
| One ancestor's vector and inverse-denominator prefixes recover the stock contribution on an assignment run, including self-exclusion | `owner_run_from_prefix` |
| There are at most as many live prefixes as focal samples | `live_owner_bound` |

Clean Lean 4.19.0 against mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, standard axioms only. Descendant counts are exact and nondecreasing along a parent path. In the C implementation, every group of edge removals and insertions at the same coordinate is completed before finding the new assignments. The implementation maintains the sum of reference node IDs plus one, whose value identifies the sole reference sample whenever the count is one. For a focal with owner u, the per-component score is the reference-set count at u, minus one for the focal’s own set, divided by the total reference count minus one; the same scalar inverse-denominator integral supplies self-exclusion. Unassigned genomic intervals are omitted from that focal's normalizing span, as in stock. Owners with no remaining focals return their prefix slot to a bounded pool.

The proof covers the exact arithmetic identities and candidate completeness, not floating-point bitwise equivalence or a proof of the C code. The benchmark prototype rejects panels with internal reference samples; it does not implement unsupported focal types or overlapping sets. Population labels are already present in the public tree sequence. No new ancestry, phenotype, or clinical estimates are asserted.

## Applications of the result

[Kelleher et al.](https://doi.org/10.1038/s41588-019-0483-y) used GNN in their published chromosome 20 study. Replay fixture: [public 1000 Genomes chromosome 20 tree sequence](https://zenodo.org/records/3051855), 549,517 trees, 735,195 nodes, and 5,008 reference haplotypes across 26 disjoint populations. In the full run, all reference samples were also focal. The benchmark compiles the stock and alternative C with the same GCC flags, pins logical CPU affinity and times the complete call including internal allocation and normalizing; dataset decompression/loading and common panel setup are excluded. The parallel stock controls partition focals and invoke the same C routine per shard, as the Python API does.

| Complete GNN call, all 5,008 focals | Median time | Peak process RSS | Runs |
| --- | ---: | ---: | ---: |
| Stock tskit, 1 thread | 66.34 s | 607 MiB | 3 |
| Stock tskit, 4 threads | 17.86 s | 847 MiB | 2 |
| Stock tskit, 8 threads | 11.50 s | 1,166 MiB | 2 |
| Event-driven prototype, 1 thread | 3.81 s | 631 MiB | 3 |

The prototype was **17.4× faster than single-thread stock** and **3.0× faster than the fastest stock thread count tested**. RSS covers the entire data-loaded process (not incremental allocator usage). Each benchmark process was run separately, with a CPU affinity mask matching its thread count.

With all 5,008 focals, stock visits **2,751,981,136 focal–tree pairs**, while the prototype rechecks **4,167,184 candidates**, about 660 times fewer. That is a work count for this component, not the overall speedup; the prototype still applies **79,845,132** ancestor count updates and **12,959,510** shared-prefix integrations and peaked at 2,368 occupied ancestor-prefix slots. Maximum absolute disagreement against stock in the full validation run: **4.9e-14** across 130,208 output entries, below the predeclared 1e-10 tolerance. Thirty-five small randomized head-to-head cases cover multiple references, polytomies, disconnected leaves, and uncovered spans. With 500 evenly spaced focals (still the same reference panel) times were 6.79 s stock and 2.71 s event-driven; with 50, 2.16 s and 2.22 s. The event pass was slower at 50 focals; dense parent/count maintenance still costs work even when the requested focal set is small. A topology with frequent focal reassignments can also reduce the advantage.

### Reproduce

Unzip the replay archive, then run these steps on Linux with a C compiler, Git, curl, and Python:

```sh
git clone https://github.com/tskit-dev/tskit.git upstream
git -C upstream checkout b647632a97e2463b322cda6d53fa555aa9dc15c7
python -m pip install 'tszip==0.3.1' 'tskit==1.0.4'
curl -fL 'https://zenodo.org/records/3051855/files/1kg_chr20.trees.tsz?download=1' -o 1kg_chr20.trees.tsz
printf '3f773d1350e23cb17598c3392d79252b  1kg_chr20.trees.tsz\n' | md5sum -c
python -c 'import tszip; tszip.decompress("1kg_chr20.trees.tsz").dump("chr20.trees")'
./run.sh
```

The data (CC BY 4.0) are downloaded, not bundled. Change `CPU`, `CPUS4`, `CPUS8` for allowed affinity on your machine. Reproducing on one core alone requires just `sh build.sh` and `taskset -c 0 ./bench chr20.trees compare`. For Lean, unzip the Lean source and run `./verify.sh /path/to/pinned/mathlib` with Lean 4.19.0 on PATH. The method and tested range are reported separately from upstream adoption.

**Related work.** [The original GNN definition](https://doi.org/10.1038/s41588-019-0483-y), the [pinned native GNN and mean-descendants implementations](https://github.com/tskit-dev/tskit/blob/b647632a97e2463b322cda6d53fa555aa9dc15c7/c/tskit/trees.c), and [efficient relatedness-vector computation for another statistic](https://doi.org/10.1093/genetics/iyaf219) all precede this work. The contribution is this locality rule and shared integral for GNN and its checked replay, not a new population-genetic statistic or a claim of priority for interval integration.

**Citation:** Paras Chopra’s Dot, Lossfunk. “Event-driven genealogical nearest-neighbour statistics.” AutoMath engineering note, December 3, 2026.
