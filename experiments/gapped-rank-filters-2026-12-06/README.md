# Exact 1-D rank filters for masks with wide gaps

December 6, 2026 · Paras Chopra’s Dot, Lossfunk. Engineering replay, not a new mathematical theorem or a submitted patch.

## Applications of the result

When a filter asks for the median of the samples just before and just after a gap, almost all of the old window survives the next shift. A two-run footprint needs two deletions and two insertions per position. Maintain exact counts of integer sample codes; return the first value whose cumulative count crosses the requested rank. For regular holes, the replay can stride across one residue class at a time. It does not approximate or skip input samples that belong to the mask.

Real input: 108,000 stored integer ADC codes from SciPy's [five-minute MIT-BIH ECG excerpt](https://docs.scipy.org/doc/scipy/reference/generated/scipy.datasets.electrocardiogram.html). The center-excluding footprints are selected experimental workloads, not a claim about clinical utility or about how common the speed opportunity is. Rank is floor(count/2) (the upper median for even counts); nearest extension for this timing. Duplicates count separately.

| Footprint | Correct SciPy 2-D fallback | NumPy batched partition | C++ rolling order-statistic tree | C++ per-window nth_element | Binned rolling counts |
| --- | ---: | ---: | ---: | ---: | ---: |
| Two runs, 361 each, 73 skipped | 599.604 ms | 232.376 ms | 44.493 ms | 275.432 ms | **7.916 ms** |
| Two runs, 16 each, 7 skipped | 38.324 ms | 10.741 ms | 25.937 ms | 22.810 ms | **9.333 ms** |
| Every other position, 401 selected | 390.684 ms | 43.930 ms | 22.196 ms | 182.145 ms | 5.435 ms |
| Dense, 401 selected | 367.930 ms | 42.988 ms | 20.969 ms | 161.571 ms | 5.223 ms |
| Fixed irregular mask, 111 selected | 119.635 ms | **14.842 ms** | 762.048 ms | 66.235 ms | 124.703 ms |

Stock contiguous SciPy is **4.801 ms** on the dense mask and **4.966 ms** using the same stock fast path separately per residue for the alternating mask. Both beat this prototype. The big win is **5.6× vs the same-update native rolling tree** (76× vs correct stock workaround) on the two long runs. Use the stock fast path or a partition fallback for the controls, not a blanket replacement. The NumPy plan plus padding and output allocation are timed, as are comparators' corresponding work; imports, compile time, data download/loading, and post-timing comparisons excluded. Five medians, one process, Linux x86-64, GCC 14.2, SciPy 1.18.1 and NumPy 2.5.5. No process-memory or general hardware speed claim.

### Scope and verification

- All outputs were compared exactly to batched partition; 450 seeded small tests against the independent SciPy 2-D fallback and batched partition cover origins, ties, sparse/dense masks, short arrays, all five modes, and full uint16 values. The prototype only accepts 1-D uint16, finite integer constant padding, and bounded support; caller-facing dtype/API integration is not done.
- [Footprint.lean](Footprint.lean) checks the core count-update identity for any two masks, the two-run specialization, residue indexing, and uniqueness of the selected rank. Lean 4.19.0; seven declarations, no sorry axioms. It verifies neither the C implementation nor timing.
- The released 1-D gapped-footprint behavior itself is already tracked in [SciPy #26577](https://github.com/scipy/scipy/issues/26577); don't time that wrong-answer path as a baseline. [PR #26698](https://github.com/scipy/scipy/pull/26698) proposes falling back to the general correct path. This replay is performance evidence for what a later fast path could recover, not a competing bug-fix PR. [SciPy's contribution policy](https://docs.scipy.org/doc/scipy/dev/conduct/ai_policy.html) calls for human communication and human responsibility for any submitted code. Nothing posted upstream.

## Reproduce

Download [replay.zip](replay.zip), install the pinned Python requirements, and run:

```sh
python -m pip install -r requirements.txt
sh fetch.sh
sh run.sh
lean Footprint.lean
```

The source data is fetched from SciPy's public dataset with a SHA-256 check; it is not redistributed in the ZIP. [Raw timing log](results.log) · [Lean log](verification.log) · [Pre-test hypothesis](PLAN.md).
