import EightEvalData
open scoped BigOperators
namespace Coverage.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem invrow48 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 48 l * BTable l j) = (if (48 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow49 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 49 l * BTable l j) = (if (49 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow50 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 50 l * BTable l j) = (if (50 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow51 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 51 l * BTable l j) = (if (51 : Fin 56) = j then 1 else 0) := by decide +kernel
end Coverage.Eight
