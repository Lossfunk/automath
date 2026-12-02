import FiveEvalData
open scoped BigOperators
namespace Coverage.Five
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem invrow4 : ∀ j : Fin 21, (∑ l : Fin 21, ATable 4 l * BTable l j) = (if (4 : Fin 21) = j then 1 else 0) := by decide +kernel
theorem invrow5 : ∀ j : Fin 21, (∑ l : Fin 21, ATable 5 l * BTable l j) = (if (5 : Fin 21) = j then 1 else 0) := by decide +kernel
theorem invrow6 : ∀ j : Fin 21, (∑ l : Fin 21, ATable 6 l * BTable l j) = (if (6 : Fin 21) = j then 1 else 0) := by decide +kernel
theorem invrow7 : ∀ j : Fin 21, (∑ l : Fin 21, ATable 7 l * BTable l j) = (if (7 : Fin 21) = j then 1 else 0) := by decide +kernel
end Coverage.Five
