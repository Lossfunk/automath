# Proof reproduction

With elan installed, run `lake update`, `lake exe cache get`, then
`lake build`. Axiom audit: lean.log. The Lean statements check eligible
offset equality, equality of feasible costs, and the monotone-cost
dominance argument. They do not verify the Python/C++ bridge or
floating-point execution; exact bytes are compared in the replay.
