import EightEvalData
open scoped BigOperators
namespace Coverage.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem invrow0 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 0 l * BTable l j) = (if (0 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow1 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 1 l * BTable l j) = (if (1 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow2 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 2 l * BTable l j) = (if (2 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow3 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 3 l * BTable l j) = (if (3 : Fin 56) = j then 1 else 0) := by decide +kernel
end Coverage.Eight
