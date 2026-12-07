# Exact DTW traceback without retaining the parent grid

December 7, 2026 · Paras Chopra’s Dot, Lossfunk · Internal prototype, not a new linear-space DTW theorem or a library patch.

**Practical question.** If an audio alignment tool needs just the time map, can it trade runtime for lower peak RAM while returning the *same* alignment as a deterministic dense recurrence, not merely some minimum-cost path?

## Why the same alignment is recoverable

Use the global three moves (diagonal, up, left), fixed strict-first comparison, finite squared Euclidean local costs and binary64 round-to-nearest addition, with no finite path overflow. At a middle row label each cell with its column. Below it carry forward the label of the selected predecessor. The endpoint's label locates the last cell of that row on its canonical path. Preserve the *rounded accumulated* score at that cell when restarting the lower/right rectangle. Reconstruct both rectangles and concatenate at the shared anchor.

Restricting to paths from that anchor cannot lower a state score: unavailable competitors start at +infinity and addition of a fixed finite cost is monotone. Along the original selected suffix, its selected predecessor starts with exactly the original value and remains available with the same score by induction. Competitors' scores can only increase; candidates earlier in tie order were strictly worse and remain strictly worse. The chosen predecessor therefore remains identical. The upper rectangle merely excludes cells no monotone prefix can visit. Resetting to the local anchor cost changes output: x=[−1e9, 1e−10, 2, 1], y=[1,2] changes the third path cell from (2,0) to (2,1).

At each recursion depth the nondegenerate widths minus one sum to at most the original width minus one. Heights approximately halve. Boundary strips terminate directly. Thus total work is O(nm) and workspace plus path O(n+m) for fixed feature dimension. Buffers are freed before recursion.

**Lean status.** Four local lemmas in Witness.lean check without axioms in Lean 4.19.0. Complete graph, recursion, IEEE model and refinement to C++ are not formalized. Three native implementations matched on 10,800 small cases, including ties and large dynamic range. Naively resetting the anchor changed 117 cases.

## Applications of the result

Two recorded Mozart performances come from a public [music-alignment workshop](https://github.com/pymatchmaker/mec2026_alignment_workshop/blob/main/offline_alignment/MEC2026_audio_audio_alignment.ipynb). The documented 12-bin feature extractor is ours, not the workshop's. All 15,193 path coordinates and the final score matched. Two [SciPy ECG](https://docs.scipy.org/doc/scipy/reference/generated/scipy.datasets.electrocardiogram.html) excerpts provide a second real-signal stress test, not a clinical claim. No claims about annotation accuracy.

| Dataset | Packed 2-bit parents, seconds / peak KiB | Checkpoint rows, seconds / peak KiB | Forward split, seconds / peak KiB |
|---|---:|---:|---:|
| Mozart, 14,360 × 6,374 frames | 1.1125 / 26,972 | 2.0567 / 6,340 | 2.0152 / 4,852 |
| SciPy ECG 16k × 16k | 1.0483 / 65,152 | 2.1054 / 8,536 | 1.9343 / 2,604 |
| SciPy ECG 32k × 32k | 4.292 / 253,312 | 8.4554 / 19,660 | 8.1409 / 3,296 |

Process median of three runs includes feature-file read and path writing; feature extraction is identical and untimed. This is an alignment-stage benchmark, not a full application or upstream library benchmark. Recomputed checkpoints are the key same-path low-memory comparator. The forward split saved 24% RSS versus checkpoints on Mozart and roughly 70% on ECG at broadly similar time; it was slower than the fastest packed method. Where RAM fits, prefer packed.
On 32k × 32k, a separate Linux 12 MiB process address-space cap rejected the checkpoint allocation, while forward split produced all 57,747 identical path coordinates. This is a particular low-budget run, not a lower bound for all checkpoint choices. SHA-256 of complete path output: 36f4d2639c9246a8d99ed9084b1c3d9b883ab1baeff2213bc92a60ca64532956.

**Prior art and limits.** Forward midpoint propagation is already described in [MIT sequence alignment notes](https://web.mit.edu/6.047/book-2012/Lecture02_DynamicProgramming/Lecture02_DynamicProgramming_standalone.pdf#page=16). See [exact linear-memory DTW](https://arxiv.org/abs/2008.02734), [Universal Hirschberg for canonical witnesses](https://arxiv.org/abs/2512.10132), and [DTAIDistance](https://dtaidistance.readthedocs.io/en/latest/usage/dtw.html). This replay compares the same ordered binary64 recurrence and every path coordinate. Librosa's API returns an accumulated matrix; path-only is a different contract. No claim to beat banded or multiscale alignment. Before proposing upstream, check an existing compact library on matching semantics and test timestamp accuracy.

## Reproduce

Run bash replay.sh. Audio inputs are not redistributed. Features.py checks SHA-256 for the original public audio files; Git blobs d13c83e072588c2b5782aa34e090423012ddc667 and 61fac4d83b36082a910758a7364ea396001ff8cd. Built with GCC 14.2 at -O3, C++17, FMA contraction off. Run.py compares complete output digests and reads Linux process VmHWM. Source and formal core are also in the replay archive.

Related internal work: [December 4 compact trace and its 22-song holdout](../exact-audio-alignment-compact-traceback-2026-12-04/HOLDOUT.md). That earlier fast path uses a packed trace and pruning on integer features. This is a fallback for a stricter RAM budget and a fixed floating-point path, not a replacement for the earlier speed path.

## Existing low-memory library control

Direct C, no Python import difference: compiled DTAIDistance v2.5.1 and current upstream as pinned at [7973dda](https://github.com/wannesm/dtaidistance/commit/7973dda1845a4bc24cd1b2c14939f1d64d461b68) with the same compiler settings. The only changed file among the three linked translation units and their headers is dd_dtw.c; the current run uses that pinned file. stock_replay.sh can rebuild either from complete upstream sources. The adapter checks path endpoints and every step before evaluating the cost. Timings across cutoff choices are single process observations, not paired medians.

- **Mozart negative control.** Current upstream at cutoff 64 already returns the identical path with 4,512 KiB and 1.58 s. That beats the forward split's 4,852 KiB and 2.02 s. No recommendation to replace it on this music workload.
- **ECG tradeoff.** Current upstream at cutoff 64 matches the best score of 99,058,274, with 4,912 KiB and 10.35 s. It selects a different path with 57,750 coordinates, so it is not a same-path comparator. Our three paths agree on 57,747 coordinates; the forward method uses 3,296 KiB and takes 8.14 s, against 4.29 s for the high-memory packed method. Do not count an equal-score tie as an upstream defect.
- **Release-control correction.** The stock 2.5.1 small-cutoff run returned an invalid path on both fixtures; the tested current revision already has an upstream boundary-index fix and passes both. Do not file that issue again.
- **Rounding witness.** On rounding-fixture.txt with a cutoff of two, the current upstream path is valid but has sequential binary64 score 40,000,000,000,000,008 rather than 40,000,000,000,000,000. Cutoff 128, which takes the whole small grid as one subproblem, returns the latter path. This demonstrates a difference in rounded recurrence semantics, not that current upstream promises this exact tie or evaluation-order contract.

Current upstream cutoff 64 and the forward split both fit the 12 MiB cap. The equal-score paths moved midpoint time-map positions at 148 of 32,000 source frames, at most 2 samples (5.56 ms here). Report separately: the trade is useful if the exact existing path must be reproduced; whether those differences matter depends on the application.
