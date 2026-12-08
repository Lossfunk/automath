import Lake
open Lake DSL
package optimalRankTransfer where
  version := v!"1.0.0"
require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "c44e0c8ee63ca166450922a373c7409c5d26b00b"
@[default_target]
lean_lib RankTransfer where
  roots := #[`Breakpoint, `Cohort, `Delete, `Expect, `Finish, `Floor, `Layers, `Lift, `LimitCompare, `Local, `OptimalDelete, `OptimalExact, `OptimalFinish, `OptimalLayers, `OptimalLift, `OptimalPrefix, `OptimalRealization, `PairAverage, `Prefix, `Raise, `Realization, `Sampling, `Smooth, `SortBridge, `Weights]
