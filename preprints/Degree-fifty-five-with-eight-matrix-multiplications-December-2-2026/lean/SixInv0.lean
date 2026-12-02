import SixEvalData
open scoped BigOperators
namespace Coverage.Six
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem invrow0 : ∀ j : Fin 33, (∑ l : Fin 33, ATable 0 l * BTable l j) = (if (0 : Fin 33) = j then 1 else 0) := by decide +kernel
theorem invrow1 : ∀ j : Fin 33, (∑ l : Fin 33, ATable 1 l * BTable l j) = (if (1 : Fin 33) = j then 1 else 0) := by decide +kernel
theorem invrow2 : ∀ j : Fin 33, (∑ l : Fin 33, ATable 2 l * BTable l j) = (if (2 : Fin 33) = j then 1 else 0) := by decide +kernel
theorem invrow3 : ∀ j : Fin 33, (∑ l : Fin 33, ATable 3 l * BTable l j) = (if (3 : Fin 33) = j then 1 else 0) := by decide +kernel
end Coverage.Six
