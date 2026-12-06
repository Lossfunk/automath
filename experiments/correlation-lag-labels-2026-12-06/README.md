# Same-mode correlation: values and lag labels disagree

December 6, 2026 · Paras Chopra’s Dot, Lossfunk

**Status:** Native SciPy reproduction and independent exact oracle; pinned CuPy lag and FFT crop functions executed with NumPy arrays as a source check. **No CUDA execution.** [SciPy #27023](https://github.com/scipy/scipy/issues/27023) already has an independent contributor proposing the same correction. This is a downstream audit and waveform replay, not a claim of first discovery or an upstream patch.

## Applications of the result

For positive input lengths N and M, the length-N same-mode score array starts at full-correlation index floor((M−1)/2), so the lag for array index i is `i - M//2`. The stock lag helper instead centers a list of N+M−1 labels independently. Lean checks that this shifts every label by **+1** exactly when **N is odd and M is even**, including when N < M. The values and the peak's location in the returned array do not change.

- **Minimal case:** `x=[0,1,0]`, `y=[1,0]`. The same-mode scores are `[0,0,1]`. Stock SciPy attaches lags `[0,1,2]`, whereas the corresponding slice of the full correlation is labeled `[-1,0,1]`. The returned maximum is at lag +1, not +2.
- **Native SciPy 1.18.1:** direct, FFT and auto matched the exact integer oracle for 2,304 small length pairs and 805 controlled window pairs from [public PocketSphinx speech](https://github.com/cmusphinx/pocketsphinx/blob/f20ff1b7a5db64c5e892a798479e20df86e79a35/test/data/goforward.raw). At 1,001 × 1,000 all 161 peak *labels* differed by one; **144** recovered injected shifts with corrected labels vs **1** with stock labels. At 1,001 × 1,100, **143 vs 1**. All other parity controls were unchanged. A sample is 62.5 μs at 16 kHz. Windows reuse one recording and shifts are injected, not a population estimate. The remaining misses come from the raw correlation choosing a different peak.
- **CuPy source transfer:** the pinned [lag helper](https://github.com/cupy/cupy/blob/24ad40ff38d9407d856666f0eb9cf8d6700664b9/cupyx/scipy/signal/_signaltools.py#L424) and [FFT post-crop](https://github.com/cupy/cupy/blob/24ad40ff38d9407d856666f0eb9cf8d6700664b9/cupyx/scipy/signal/_signaltools_core.py#L174) exhibit the mismatch when the two Python functions run against those NumPy arrays. That checks the actual source logic, not CuPy runtime dispatch or CUDA kernels. Run `gpu-check.py` on an accelerator before proposing a CuPy issue; it prints FFT, direct and auto separately. [Original CuPy feature PR](https://github.com/cupy/cupy/pull/7707).
- **Memory scope:** the lag-only vector for N=4,097, M=1,000,000 retains **8,032,768 bytes** under the stock SciPy helper versus **32,776 bytes** for a direct int64 output range. A peak-only caller needn't allocate a lag vector at all. This does not reduce the storage or runtime of the correlation calculation itself. Microtimings are diagnostic only.

## Reproduce

[Lean proof](LagParity.lean) · [Axiom audit](lean-results.txt) · [Native run log](native.txt) · [Replay ZIP](replay.zip)

With SciPy 1.18.1, NumPy 2.5.5 and Lean 4.19.0: `sh fetch-pinned.sh`, `python replay.py`, and `lean LagParity.lean`. The archive has the replay scripts and logs, not the public audio or copies of upstream source. No external messages, issues or PRs were sent.

