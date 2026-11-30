# Build the formalization

Use Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Start with the official mathlib checkout and its pinned dependencies. Inside that checkout, run `lake exe cache get`, copy these Lean sources into one directory, and run the following with the source directory on `LEAN_PATH` in addition to the mathlib Lake paths.

```text
Scalar Gain SuffixVariance RankBudget SuffixMoment Concentration OccurrenceLaw
ChooseCut Reservoir ThreeValues StreamReservoir ReservoirLaw FinalUpper
GapHamming SquareRootGap Regime BlockStream StreamReduction
```

For each module name `M` above, execute `lean -o M.olean M.lean` in order. Run with the pinned binary, not a globally updated Lean. The separate clean-check log identifies the verified sources and reports the theorem axiom sets.

## Theorem map

- `SuffixMoment.lean`: exact finite-population mean and harmonic second-moment bound.
- `Reservoir.lean` and `ReservoirLaw.lean`: streaming record invariant, a bijection from positions to per-label suffix ranks, and the uniform position law.
- `FinalUpper.lean`: two-cut guarantee for the suffix counter implementation under independent online replacement draws, at the finite error and sample constant in the preprint. Randomness is stated as laws of the coin source, not as an unverified Lean axiom.
- `GapHamming.lean`, `SquareRootGap.lean`, `Regime.lean`: exact comparison, promised-side decoding and explicit inverse-error regime.
- `BlockStream.lean`, `StreamReduction.lean`: the actual stream, exact loss identification, and failure-preserving state handoff from any one-pass optimizer.

The external, published one-way Gap-Hamming communication theorem is not formalized in this package. No claim is made about floating-point implementation, cryptographic randomness, or wall-clock performance.
