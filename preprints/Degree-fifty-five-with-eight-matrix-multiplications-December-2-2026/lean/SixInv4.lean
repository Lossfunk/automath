import SixEvalData
open scoped BigOperators
namespace Coverage.Six
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem invrow16 : ∀ j : Fin 33, (∑ l : Fin 33, ATable 16 l * BTable l j) = (if (16 : Fin 33) = j then 1 else 0) := by decide +kernel
theorem invrow17 : ∀ j : Fin 33, (∑ l : Fin 33, ATable 17 l * BTable l j) = (if (17 : Fin 33) = j then 1 else 0) := by decide +kernel
theorem invrow18 : ∀ j : Fin 33, (∑ l : Fin 33, ATable 18 l * BTable l j) = (if (18 : Fin 33) = j then 1 else 0) := by decide +kernel
theorem invrow19 : ∀ j : Fin 33, (∑ l : Fin 33, ATable 19 l * BTable l j) = (if (19 : Fin 33) = j then 1 else 0) := by decide +kernel
end Coverage.Six
