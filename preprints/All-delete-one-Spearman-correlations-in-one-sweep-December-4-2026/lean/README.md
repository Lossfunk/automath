# Proof reproduction

With elan installed, run `lake update`, `lake exe cache get`, then `lake build`.
The source was checked with Lean 4.19.0 against the pinned mathlib revision;
the axiom audit is in lean.log. No proof admissions. The development
checks the mathematical reduction, not the C++ code, the Fenwick loop
implementation or the floating-point confidence-interval solver.
