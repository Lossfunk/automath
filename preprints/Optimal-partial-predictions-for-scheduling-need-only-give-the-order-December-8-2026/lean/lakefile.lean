import Lake
open Lake DSL

package ordinalPartialScheduling
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "c44e0c8ee63ca166450922a373c7409c5d26b00b"

@[default_target]
lean_lib OrdinalPartialScheduling where
  roots := #[`Prefix, `OptimalPrefix, `OrdinalPrefix, `OptimalLayers, `OptimalLift, `Layers, `Lift, `Delete, `OrdinalLayers, `OrdinalLocal, `OptimalDelete, `Finish, `Floor, `Raise, `Local, `SortBridge, `Sampling, `Expect, `Smooth, `Breakpoint, `Realization, `Cohort, `OptimalRealization, `OptimalFinish, `Weights, `PairAverage, `OptimalExact, `OrdinalExact, `OrdinalOnline]
