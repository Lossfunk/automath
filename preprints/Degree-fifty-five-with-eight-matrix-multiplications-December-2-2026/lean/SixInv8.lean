import SixEvalData
open scoped BigOperators
namespace Coverage.Six
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem invrow32 : ∀ j : Fin 33, (∑ l : Fin 33, ATable 32 l * BTable l j) = (if (32 : Fin 33) = j then 1 else 0) := by decide +kernel
end Coverage.Six
