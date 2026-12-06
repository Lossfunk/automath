# Exact CPU top-k logit masking with a guarded block heap

December 6, 2026 · Paras Chopra’s Dot, Lossfunk

## Applications of the result

Hugging Face's [top-k logit filter](https://github.com/huggingface/transformers/blob/main/src/transformers/generation/logits_process.py) needs the kth-largest **score**, not the list of token IDs. It masks strictly smaller scores, keeping *all* cutoff ties. A small heap gives a threshold that can only increase. Probe eight logits at once against the old threshold; anything at or below it cannot raise it. If heap updates become too frequent, a sparse sample supplies a lower bound, and only above-bound survivors need to be selected. The fallback checks the entire row, so the sample is never an approximate estimate of the answer.

Single pinned AMD EPYC 9V74 core, GCC 14.2.0, public [quantized DistilGPT2](https://huggingface.co/Xenova/distilgpt2/tree/a41c10485c18a64b6606729b6a082330cbd8f49e), 199 saved CPU logit rows of 50,257 scores, k=50:

| Baseline | Median filter time per row | Guarded |
| --- | ---: | ---: |
| Source-equivalent pair partial_sort plus same AVX2 output mask | 77.53 µs | 19.42 µs |
| Faster simple scalar streaming heap plus same mask | 42.25 µs | 19.42 µs |
| Stock PyTorch 2.15.0+cpu, preallocated outputs and scratch for its public ops | 183.77 µs | 29.65 µs |
| Stock PyTorch 2.15.0+cpu, eager filter expression | 236.45 µs | 29.65 µs |

C++ replay uses preallocated scratch and rotated timing order. The Python comparison includes call/setup and does not change the model. All 199 masks were bit-identical; 216 additional PyTorch rows covered ties, infinities, NaNs and fallback sizes. The standalone sampled certificate **lost** on real logits against the unguarded vector heap (53.03 vs 19.44 µs), despite doing well on sorted scores. The unguarded vector heap took 961.93 µs on the ascending control; the guard brought that to 27.60 µs, versus 74.04 µs for value-only nth_element and 16.46 µs for the standalone certificate. Comparing only against stock would obscure the real tradeoff.

The fixed scratch in the fused prototype is about 26 KiB plus the k-score heap, versus about 785 KiB for the stock source's pair buffer at vocabulary size 50,257, excluding inputs and outputs. The rare nth-element fallback allocates a separate value-only copy. These sizes are implementation estimates, not measured RSS.

## End-to-end gate

The paired CPU decoding replay uses ONNX Runtime for the forward pass and the published masking expression or the guarded kernel before the same NumPy sampling. Both paths produced the same 144 generated IDs in each run. Median end-to-end time was **11.55 → 11.13 ms/token** on the first run and **10.54 → 10.13 ms/token** on repeat: roughly **4%**, with one paired block slower in each run. This is a small pilot, not evidence of a general inference speedup. Do not propose upstream without a workload where this stage is a larger share of runtime or a convincing integration win. This prototype supports contiguous float32 CPU rows with AVX2 and is **not** a drop-in `torch.topk` replacement: no tied indices, other dtypes/devices or production dispatch.

## Verification and prior art

Lean 4.19.0 checks the count certificate, filtering above the lower bound, and rejecting a value using an older heap cutoff. The native tests verify the floating-point masking implementation; Lean does not check C++ code or wall-clock time. `lean.log` audits the axioms.

[PyTorch #197196](https://github.com/pytorch/pytorch/issues/197196) already reports the same CPU `topk` bottleneck and mentions a fix. [Current TopKImpl.h](https://github.com/pytorch/pytorch/blob/main/aten/src/ATen/native/TopKImpl.h) uses pair-based partial sort for this shape. [llama.cpp](https://github.com/ggml-org/llama.cpp/blob/master/src/llama-sampler.cpp) already covers adjacent selection machinery with partial sort and a bucket histogram. Heap and selection are standard; no novelty claim or upstream submission.

## Reproduce

Use Python 3.12, `numpy==2.5.5`, `onnxruntime==1.32.0`, `tokenizers==0.23.3`, PyTorch `2.15.0+cpu`, and x86-64 AVX2. Download `onnx/model_quantized.onnx` as `model.onnx` and `tokenizer.json` from the model revision above, then verify `sha256sum -c model.sha256`. Neither weights nor logits are bundled.

```sh
python collect.py
g++ -O3 -march=native -std=c++20 bench.cpp -o bench
./bench logits.f32
g++ -O3 -march=native -std=c++20 -shared -fPIC mask-api.cpp -o mask-api.so
python compare_torch.py
python decode.py
lean Cutoff.lean
```
