import ReflectedFinal
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

namespace EdgeVariance.Reflected
def centeredInitial2 (x : State 2) : ℝ := if x.val=2 then 1 else 0
def blockSign (i : ℕ) : ℝ := if i<2 then 1 else -1

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem balanced_start_counterexample :
    actualVariance centeredInitial2 P increment 3 (alternating 1) = 3 ∧
    actualVariance centeredInitial2 P increment 3 blockSign = 5 := by
  constructor <;> norm_num [actualVariance,Fin.sum_univ_succ,centeredInitial2,P,adjacent,
    degree,increment,alternating,blockSign,pathEval,shift]

end EdgeVariance.Reflected
#print axioms EdgeVariance.Reflected.balanced_start_counterexample
