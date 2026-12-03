# Pooled verification of 256 sparse linear solves: exploratory result

This experiment followed a formal exact-arithmetic proof. It is a research
checkpoint, not a preprint, proof of priority, PETSc/QUDA integration, or
claim of a large application win.

## What was proved

One bad normalized residual over tolerance forces at least one of the two
sign choices on that vector to fail a pooled norm check, whatever the other
signs. Lean 4.19.0 checks the finite exact bound for an adaptive tree reusing
the same masks: the fraction of random worlds incorrectly clearing an
entire batch is at most D/2^q, where D is the chosen bad leaf's maximum
ancestor count and q is the number of independent full masks. This is
global batch acceptance for frozen outputs, not simultaneous localization
of all errors. The integer proof applies to rational coordinates after a
common positive scaling; the operator-pooling, sibling-subtraction, and
conditional enclosure lemmas are checked separately. The exact energy
identity bounds rejection probability in terms of total residual energy.

The finite roundoff implementation used below is an experimental
conservative envelope under a standard hardware model, not a Lean proof
of the compiled BLAS or SciPy kernels. Existing Freivalds-style group
tests and randomized residual norms are comparators in the novelty search,
not rebranded as new work.

## What changed on a real workload

The [SuiteSparse BenElechi1 problem](https://sparse.tamu.edu/BenElechi/BenElechi1)
has 245,874 rows, 13,150,496 nonzeros, and 40,543 supplied right-hand sides.
We picked 256 predetermined columns spread across those RHS and solved with
native R Matrix/CHOLMOD. Factorization took 1.970 s and the solve 3.333 s.
The separate verifier reused those exact same outputs for every comparison.
At requested relative tolerance 10⁻⁸, using per-RHS dyadic tolerances no
larger than the requested relative value, it compared a single compiled
sparse-matrix × dense-block check with pooling the 256 columns into
23 fixed random signed probes. Use D=8 and q=23 for an ideal exact-model
false-clear bound below 10⁻⁶. The guard calculations are included in the
timings, which alternate order across seven seeds. Each gave a clearance
under both methods.

| Verification only | Median | Operator block columns |
| --- | ---: | ---: |
| Full per-RHS check, numerical guard | 1,048 ms | 256 |
| Root pooled check, tightened guard | 608 ms | 23 |

Including the separately measured same solve and factorization, that
corresponds to about **6.35 s versus 5.91 s**, a reduction of about 7%.
The sum of the stages is not a separately timed end-to-end run. The simple
pooling guard did not clear the batch and fell back to direct checking,
making it slower. At requested 10⁻¹¹, even the tighter pooled envelope did
not certify the batch; it was an inconclusive check, not evidence of bad
solutions. The archive records one/two injected-fault controls that the
pooled check rejected. No numerical risk rate was estimated from those
small controls. No test against adjoint-based Gaussian residual
certification or vendor GPU kernels ran.

**Decision:** this does not clear the large end-to-end utility bar. Keep
the result as a scope test. Revisit only if a real workload has many frozen
outputs, expensive independent verification, enough residual headroom,
and no cheaper adjoint/low-rank or optimized exact block method.

## Reproduce

1. Download the Matrix Market archive from the linked SuiteSparse record.
   SHA-256: `5b831fcb0213c9be233d59ffe0a5a1ac3621476c28376832a03ee6650d587886`.
   Extract it into `candidates/` (creates the `BenElechi1/` subdirectory).
   No input dataset or solved vectors are redistributed here.
2. Run `Rscript solve-batch.R 256` with native R 4.5.0 and Matrix 1.7-3
   (tested with single process and OpenBLAS using two threads).
3. With SciPy and NumPy, set `OPENBLAS_NUM_THREADS=2 OMP_NUM_THREADS=2`,
   then run `python verify-batch.py`, `python tighten.py`,
   `python compare-guard.py`, and `python check-controls.py`.
4. For Lean core sources, run `./verify-core.sh /path/to/lean` with Lean
   4.19.0. For the two Mathlib bridge modules, use `lake env lean` from a
   mathlib checkout pinned to `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
   The terminal axiom audit is in `verification.log`.

[Reproduction archive: Lean, scripts, and detailed logs](pooled-residual-audit-replay.zip)
