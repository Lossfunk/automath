import FiveEvalData
open scoped BigOperators
namespace Coverage.Five
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem invrow20 : ∀ j : Fin 21, (∑ l : Fin 21, ATable 20 l * BTable l j) = (if (20 : Fin 21) = j then 1 else 0) := by decide +kernel
end Coverage.Five
