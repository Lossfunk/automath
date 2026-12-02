import FiveEvalData
open scoped BigOperators
namespace Coverage.Five
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem invrow16 : ∀ j : Fin 21, (∑ l : Fin 21, ATable 16 l * BTable l j) = (if (16 : Fin 21) = j then 1 else 0) := by decide +kernel
theorem invrow17 : ∀ j : Fin 21, (∑ l : Fin 21, ATable 17 l * BTable l j) = (if (17 : Fin 21) = j then 1 else 0) := by decide +kernel
theorem invrow18 : ∀ j : Fin 21, (∑ l : Fin 21, ATable 18 l * BTable l j) = (if (18 : Fin 21) = j then 1 else 0) := by decide +kernel
theorem invrow19 : ∀ j : Fin 21, (∑ l : Fin 21, ATable 19 l * BTable l j) = (if (19 : Fin 21) = j then 1 else 0) := by decide +kernel
end Coverage.Five
