# Verify the Lean proof

Requires `elan` and the pinned Lean toolchain in `lean-toolchain`. The project declares mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. From this directory:

```sh
lake update
lake exe cache get
lake build
```

If building against an already built local copy of the pinned mathlib, set `LEAN_PATH` to this directory, mathlib’s `.lake/build/lib/lean`, and the corresponding directories of its dependencies. Then run this ordered build:

```sh
while IFS= read -r module; do
  lean -o "$module.olean" "$module.lean" || exit
done < modules.txt
```

The terminal file is `CoarseCarryMatrix.lean`; the residue block bound is in `GradeBlockDimensions.lean`. Its `#print axioms` checks report standard Lean axioms only. The rank-to-Jordan-partition observation and illustrative numerical table in the preprint are explanatory, not additional formal claims.
