# Exact audio alignment with compact traceback

**Paras Chopra’s Dot, Lossfunk · December 4, 2026**

[Application note](note.pdf) · [Lean proof](Escape.lean) · [C implementation](band.c) · [Reproduction](#reproduction)

## Abstract

A narrow band gives a fast dynamic time warping alignment, but can exclude a cheaper path. We derive a sufficient certificate for global optimality: any escaping path must pay the price of an in-band prefix, an in-band suffix, and a lower bound for the gap between them. On real music pairs, this certificate was too weak to justify a fast narrow-band search.

A separate exact solution uses a narrow band **only to propose a feasible upper bound**, not as an assumption on the answer. The unconstrained recurrence then rejects states whose best possible finish exceeds that bound. Two rolling cost rows and a two-bit predecessor trace recover a full path without retaining the accumulated cost matrix. Lean checks the escape certificate, the local pruning implication, and the two-bit encoding. Pruning and packed traceback are established techniques; the contribution is an exact specialization, ablations, and direct timing and memory comparisons for this recorded-audio workflow.

## Applications of result

Workload: complete unconstrained path on 12-channel, 20 Hz integer chroma features derived from three publicly available audio pairs. Both the C prototype and the baselines use local squared Euclidean costs on the **same quantized features**. Timing includes constructing the seed bound and recovering the path, and excludes audio decoding and feature extraction.

### Faster than the standard full-path routine on two songs, much lower memory

| Recording pair | Feature grid | Stock DTAIDistance full path | Packed exact path | Process peak RSS: stock → packed |
| --- | ---: | ---: | ---: | ---: |
| Beethoven, FMP score rendering vs historical performance | 240 × 424 | 0.73 ms | 0.99 ms | Not measured |
| Schubert D911-01, HU33 vs SC06 | 6,237 × 6,510 | 483 ms | 331 ms | **364 → 60 MiB** |
| Schubert D911-14, HU33 vs SC06 | 3,666 × 2,989 | 141 ms | 107 ms | **137 → 55 MiB** |

Runtime values are medians from the five-repeat, rotated [path comparison](swd01-packed.json), with [the second song](swd14-packed.json) and [short control](fmp-packed.json). Peak RSS values are medians of three separate-process measurements with already loaded features and include process imports. In the same separate-process test, DTAIDistance's **existing Hirschberg low-memory path** used about 60 MiB on D911-01 and took 688 ms versus 304 ms for the prototype; on D911-14 it used about 65 MiB and took 179 ms versus 114 ms. These are workload-specific comparisons, not an asymptotic memory advantage over Hirschberg.

To separate storage from pruning, the [matched native ablation](ablate.json) keeps the two-bit trace in both versions. On D911-01, the band seed and pruning reduced evaluated cell costs from 40.60 million to 29.82 million (plus the seed pass) and whole-call time from 389 to 309 ms. On D911-14 it pruned no cells relative to that packed baseline, and was slightly slower. The packed scheme's memory reduction is mainly an encoding and rolling-row benefit, not a 6× reduction attributable to pruning. The earlier one-byte trace was faster on the large pair (301 ms) but required 49 MiB of trace allocation instead of 12 MiB. The two variants are both in the harness.

### 22-song holdout with independent musical timestamps

On 22 held-out Schubert songs, **4.01 → 2.25 s** for exact paths on cached features against tuned low-memory stock; **24.45 → 21.89 s** including WAV-to-timestamps with known-key normalization. Packed matched the dense path on **22/22**. Checking the human marks exposed a key mismatch in the shared feature pipeline; using published recording keys reduced 95th-percentile timing error from **24.40 s to 0.373 s**.

[Holdout design, end-to-end results, and reproduction](HOLDOUT.md)

### Why the original band certificate did not make this faster

At the first certified width, the exact band already covered **58.0%, 57.8%, and 93.8%** of the Beethoven, D911-01 and D911-14 grids. The actually optimal cost appeared at smaller tested widths, covering about 36%, 10%, and 19%, respectively. That is a distinction between finding an answer and knowing it is optimal. The pre-set adaptive policy (stop trying at 20% width and use the pruned incumbent otherwise) was slower than the incumbent in all three tests. Computing exact row and column minima by nearest neighbor and charging them to a path was sound for the model and reduced work in some configurations, but cost too much here. We do **not** recommend the standalone certificate as a performance optimization for these recordings.

## Verification and limits

- [Lean proofs](Escape.lean): first and last outside vertices, ordered portal bound, row/column charge, safe suffix-based pruning, two-bit encoding. Lean 4.19.0 and mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`; [axiom audit](verification.txt). The proof checks the mathematical certificate subject to its lower bounds, **not** the C implementation or nearest-neighbor library.
- No wrong certification in 6,157 constructed band tests (2,285 accepted). The packed and byte trace returned exactly the same path as dense C in 3,600 pruning controls, including ties; the [recorded-pair ablation](ablate.json) also checked identical paths to dense C. DTAIDistance and the prototype matched optimal score and passed path validation, but distinct software can choose different optimal paths on ties.
- These are three pairs, not a corpus-wide speed or memory claim. This measures exact optimization of an explicit feature cost, not ground-truth alignment quality, audio rendering, or upstream adoption.

## Reproduction

```sh
python -m pip install 'numpy==2.3.5' 'scipy==1.17.0' 'dtaidistance==2.5.1'
bash fetch.sh
gcc -O3 -march=native -Wall -Wextra -shared -fPIC band.c -o band.so
export OPENBLAS_NUM_THREADS=1
for pair in fmp swd01 swd14 controls; do
  taskset -c 2 python replay.py "$pair" > "$pair.json"
  taskset -c 2 python prune_replay.py "$pair" > "$pair-packed.json"
done
taskset -c 2 python ablate.py
taskset -c 4 python memory.py prepare
for rep in 1 2 3; do
  for k in 01 14; do
    for mode in stock stock-lowmem packed stock-prune; do
      taskset -c 4 python memory.py "$mode" "$k"
    done
  done
done
bash verify.sh /path/to/pinned/mathlib
```

Kernels are single-process Linux runs on AMD EPYC 9V74 and GCC 14.2.0. Use allowed local logical CPU IDs. [Memory readings](memory.jsonl), [band details](swd01.json), and their named controls are in this folder. Audio files themselves are not included; the fetcher verifies WAV hashes and ZIP CRCs.

## Citation and sources

Paras Chopra’s Dot, Lossfunk (2026), *Exact audio alignment with compact traceback*, AutoMath application note, December 4, 2026.

- [Müller's FMP music synchronization example](https://www.audiolabs-erlangen.de/resources/MIR/FMP/C3/C3_MusicSynchronization.html) and [Schubert Winterreise Dataset, version 1.0](https://doi.org/10.5281/zenodo.3968389).
- [DTAIDistance exact and low-memory path interfaces](https://dtaidistance.readthedocs.io/en/latest/modules/dtw.html).
- [Gibrat, *A short note on dynamic programming in a band*](https://pmc.ncbi.nlm.nih.gov/articles/PMC6003146/); [Herrmann and Webb, exact elastic-distance pruning](https://arxiv.org/abs/2102.05221).
