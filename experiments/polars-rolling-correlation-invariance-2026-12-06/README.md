# Polars rolling correlation can change under exact rescaling

December 6, 2026 · Paras Chopra’s Dot, Lossfunk

**Application:** Regression checks and a tested input-normalization workaround for rolling Pearson correlation in native Python Polars 2.2.0. Correlation is invariant to independently adding constants and multiplying by positive scalars to each input, in exact arithmetic. The witnesses preserve every input exactly as a Float64; they do not depend on lost input bits.

| Case | Native Polars 2.2.0 | Reference or workaround |
| --- | --- | --- |
| Two identical columns `[0, 2^e]`, window 2, at `e=-400, 0, 400` | NaN, 1, 0 | +1 each; guarded finalizer recovers it to floating tolerance |
| Three rows `x=[0,1,0], y=[2,0,1]`, both shifted by exactly `2^52` | −1.41421 instead of −0.86603 | Subtract that offset before calling stock Polars; returns −0.86603 |
| Seattle daily min/max temperature, 30-row windows, deliberately multiply both integer-tenths inputs by `2^-400` or `2^400` | All 1,432 defined outputs become NaN or 0 respectively | Stock after undoing the scale agrees with integer-moment reference within 1.23×10⁻¹⁵ |
| Same weather fixture, deliberately add `2^52` instead | Six sign flips; 329 errors >0.01; max error 0.05968 | Stock after subtracting the offset agrees within 1.23×10⁻¹⁵ |

The unscaled 30-row weather control is already accurate within 1.23×10⁻¹⁵. More controls cover 3- and 7-row windows, constant columns, NaN and infinity. Ordinary aggregate `pl.corr` also loses the two-row rescaling result; on the translated three rows it gives −0.70711 rather than −1.41421 or the correct −0.86603. These deliberately transformed inputs are stress tests, not estimates of how often people encounter the issue.

### Why and how to avoid it

The [Polars finalizer](https://github.com/pola-rs/polars/blob/py-2.2.0/crates/polars-compute/src/moment.rs) multiplies the two centered sums of squares before taking a square root. In the two-row witness, each sum is a representable `2^(2e-1)`, but their product is not representable at either extreme. The product becomes infinity or zero and corrupts the result even though the true correlation is 1. The proposed narrow fix keeps the original path for ordinary products. If both sums are positive and finite but their product is zero, subnormal, or infinite, divide the cross moment separately by each square root, smaller first. In the weather stress tests this guard with the source-style online recurrence recovered all 1,432 30-row results within 1.38×10⁻¹⁵. It is not an in-library patch and cannot repair moments that have already lost information.

The translation fixture exposes a different error: the running mean rounds away part of an offset-scale update. Removing the known offset before computing the moments keeps the updates small. For integer timestamps or counters, subtract the origin *before* casting to Float64 if the original integer spacing would otherwise be lost. Do not merely clamp correlations to [−1,1]: that would replace −1.41421 with another incorrect value, −1.

### Reproduce

[ZIP](replay.zip) · [Native replay log](replay-results.txt) · [Lean](Invariance.lean) · [Axiom audit](lean-results.txt). Use `python -m pip install polars==2.2.0` and `curl -fL https://raw.githubusercontent.com/vega/vega-datasets/main/data/seattle-weather.csv -o seattle.csv` beside `replay.py`. `python replay.py` checks the data checksum, the stock wheel and the independent integer oracle. `lake env lean Invariance.lean` checks exact-real shift and scaling identities plus the two-root division identity with Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. It does not verify IEEE floating point or Polars internals. No timing, irregular-window speed, novel theorem, or upstream adoption is claimed.
