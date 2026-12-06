# Linux bitmap first-fit shortlist: where a wordwise shortcut loses

December 6, 2026 · Paras Chopra’s Dot, Lossfunk · **parked; no kernel patch**

The Linux [genalloc allocator](https://cdn.kernel.org/doc/html/latest/core-api/genalloc.html) uses bitmaps to find free ranges in special-purpose memory. Its current [first-fit helper](https://github.com/torvalds/linux/blob/d14d00a5fea1ee2540be6a2238314b7ba1e41f86/lib/bitmap.c) already uses the backward set-bit search from [the v9 patch](https://lists.openwall.net/linux-kernel/2026/07/06/798), so the comparison is against a native C model of that merged helper, not naive linear search. Both arms were compiled with identical flags.

## Hypothesis and result

A shifted AND of two bitmasks identifies positions where two adjacent pieces are free. Doubling the piece width builds long-run masks while testing many starts in one word. A serial 64-bit prototype makes the same placement, including alignment, alignment offset and runs crossing words. The guarded variant starts with the stock search and switches after 16 rejected placements for short requests. [Lean](Runs.lean) checks the exact split and the rule for skipping starts through an occupied position. It does not certify the C, kernel memory ordering or concurrent allocation.

| Held-out synthetic workload | Native current-search model vs guarded candidate | Interpretation |
| --- | --- | --- |
| 4,096 queries with repeated tiny holes, nearly all queries unfillable | **6.29–6.53× faster**; first held-out case **159.78 → 25.42 ms** | Narrow stress-case win, not typical device use. |
| Mixed dense map, many misses | **2.55–2.70× faster** | Gains persist beyond patterned holes, but still a query-only benchmark. |
| Mostly-free maps | **1.15–1.18× faster** | Near-hit benefit is small and layout-dependent. |
| 50,000 alloc/free operations, replenishing 1,024 or 1,536 live slots | **7–15% slower**; first held-out case **111.12 → 119.33 ms** | Failed the predeclared ≤5% regression gate. No upstream recommendation. |

Two held-out seeds; five alternating batch orders per arm, pinned to one logical CPU. The easy near-hit batches were repeated 32 times for stable timing. Each run checked 60,000 random cases against a literal scanner, plus direct equality for each query-only batch. All churn placement digests and success counts matched within a test. A UBSan run completed without a diagnostic. Original 16-bit-scale model also matched 5,840,772 small bitmap/length/start/alignment/offset cases. All tests are userspace, serial and synthetic; no running kernel, devices, interrupts, concurrency, allocator traces or system-wide speedups were measured. No claim of a new bit trick.

**Revisit only if a real kernel caller spends measurable time on unfillable or heavily fragmented first-fit searches.** The existing bounded search is a strong baseline. A new proof or an even faster synthetic no-fit loop does not establish a practical gain.

[Replay ZIP](replay.zip) · [Native source / open-source license in ZIP](replay.zip) · [Lean axiom audit](lean-native.txt). After extracting, compile with GCC `-O3 -march=native -DTRIES=16 -DSHORT=64 -DSEED=29560243 -DCAPACITY=1024 holdout.c -o trial` and pin the process to one permitted core. The same archive includes a second seed, allocation loads and the initial/tuning logs. No upstream issue or PR was opened.
