import EightEvalData
open scoped BigOperators
namespace Coverage.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem invrow12 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 12 l * BTable l j) = (if (12 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow13 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 13 l * BTable l j) = (if (13 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow14 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 14 l * BTable l j) = (if (14 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow15 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 15 l * BTable l j) = (if (15 : Fin 56) = j then 1 else 0) := by decide +kernel
end Coverage.Eight
