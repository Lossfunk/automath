import SixEvalData
open scoped BigOperators
namespace Coverage.Six
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem invrow4 : ∀ j : Fin 33, (∑ l : Fin 33, ATable 4 l * BTable l j) = (if (4 : Fin 33) = j then 1 else 0) := by decide +kernel
theorem invrow5 : ∀ j : Fin 33, (∑ l : Fin 33, ATable 5 l * BTable l j) = (if (5 : Fin 33) = j then 1 else 0) := by decide +kernel
theorem invrow6 : ∀ j : Fin 33, (∑ l : Fin 33, ATable 6 l * BTable l j) = (if (6 : Fin 33) = j then 1 else 0) := by decide +kernel
theorem invrow7 : ∀ j : Fin 33, (∑ l : Fin 33, ATable 7 l * BTable l j) = (if (7 : Fin 33) = j then 1 else 0) := by decide +kernel
end Coverage.Six
