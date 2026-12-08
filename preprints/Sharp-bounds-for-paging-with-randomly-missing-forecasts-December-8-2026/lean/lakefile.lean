import Lake
open Lake DSL
package passivePaging
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "c44e0c8ee63ca166450922a373c7409c5d26b00b"
@[default_target]
lean_lib PassivePagingProof where
  roots := #[`HolePotential, `Phase, `Erasure, `Upper, `Offline, `PhaseTrace, `MarkingSemantics, `Lower, `EpochWitness, `OfflineWitness, `EpochTrace, `PagingLower, `WorstTrace, `RateScale]
