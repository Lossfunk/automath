# Verify the average-precision proofs

With elan installed, run `lake update`, `lake exe cache get`, and
`lake build`. Lean 4.19.0 with pinned mathlib checks group-prefix
counting, the exact rational deletion identity, suffix recurrence,
the zero-positive convention, and subtraction of the two
statistics. It does not verify C++, floating-point evaluation,
or validity of the BCa interval.
