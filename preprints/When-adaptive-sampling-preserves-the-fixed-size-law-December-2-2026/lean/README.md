# Lean project

Run `bash reproduce.sh` with Elan installed. The script checks the pinned sources in dependency order and prints the terminal axiom audit. Finite example checks use Lean's kernel and may take a minute. No external data or solver is required.

`ForwardHistory.lean` and `DrawProbability.lean` connect the backward count to actual forward histories and weights. `HoldoutPairs.lean` gives the finite bijective double count; `ProfileDetermines.lean` proves that the multivariate moments identify the whole finite histogram. The main transfer theorem is in `SelectiveLaw.lean`. Load `AncillaryUpdateTraces.lean` for the full verification.
