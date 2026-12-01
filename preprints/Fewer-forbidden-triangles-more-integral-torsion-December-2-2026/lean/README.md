# Lean project

Run `bash reproduce.sh` from this directory with Elan installed. This uses the Lean version in `lean-toolchain` and the mathlib commit in `lakefile.toml`. The build checks the source files in dependency order and prints the axiom audits. No Python or untrusted native computation is needed. Some finite kernel checks take time and memory.

The terminal types in `CompareTorsion.lean` are additive equivalences on the actual integral relative homology; their chain models and deletion columns are identified in `ExactTripleGeometry.lean` and `ExactFullGeometry.lean`. The normalization proof verifies a double-coordinate lattice in each case, so it checks all integer torsion and the free rank, not just ranks over fields.

To independently generate the sparse normal-form data, from this directory run `python3 generators/exact7gen.py` followed by `python3 generators/split-data.py`. These commands generate local files, so use a scratch copy if comparing them. The Python code is not part of the trusted checker. Local four-label data are in `LocalData.lean` and checked by `LocalCheck.lean`.
