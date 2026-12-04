# Lean verification

Use Lean 4.19.0 and a mathlib checkout at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. After installing that checkout's caches/dependencies, run from it:

```sh
lake env lean -o /tmp/Screen.olean /absolute/path/to/Screen.lean
```

`lean-verify.log` records the fresh standalone build's terminal axioms. The proof checks the finite rank identities and the threshold inequalities over exact reals. It does not verify the Python/C++ implementation or BLAS.
