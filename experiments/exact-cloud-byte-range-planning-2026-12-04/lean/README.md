# Lean verification

With Lean 4.19.0 and mathlib checkout `c44e0c8ee63ca166450922a373c7409c5d26b00b` and its dependencies built, run from mathlib:

```sh
lake env lean -o /tmp/Ranges.olean /absolute/path/to/Ranges.lean
```

The log prints the axioms for the endpoint reduction, prefix cap encoding, discrete convexity, integer price support and exact-count interpolation. The Python implementation and complexity accounting are not mechanized; implementation checks are independently replayed.
