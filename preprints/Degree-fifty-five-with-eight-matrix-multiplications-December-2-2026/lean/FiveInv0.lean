import FiveEvalData
open scoped BigOperators
namespace Coverage.Five
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem invrow0 : ∀ j : Fin 21, (∑ l : Fin 21, ATable 0 l * BTable l j) = (if (0 : Fin 21) = j then 1 else 0) := by decide +kernel
theorem invrow1 : ∀ j : Fin 21, (∑ l : Fin 21, ATable 1 l * BTable l j) = (if (1 : Fin 21) = j then 1 else 0) := by decide +kernel
theorem invrow2 : ∀ j : Fin 21, (∑ l : Fin 21, ATable 2 l * BTable l j) = (if (2 : Fin 21) = j then 1 else 0) := by decide +kernel
theorem invrow3 : ∀ j : Fin 21, (∑ l : Fin 21, ATable 3 l * BTable l j) = (if (3 : Fin 21) = j then 1 else 0) := by decide +kernel
end Coverage.Five
