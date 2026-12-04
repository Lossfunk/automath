# Reproduce the Lean check

With elan installed, run `lake update`, `lake exe cache get`, and
`lake build`. Lean 4.19.0 and mathlib are pinned. The source prints
the axiom dependencies of its terminal theorems; see lean.log.
There are no proof admissions. The real arithmetic, exact integer
output rule, and safe search/certification statements are checked;
the standalone C++ and floating-point scikit-image reference are
tested separately, not formalized.
