import SixEvalData
open scoped BigOperators
namespace Coverage.Six
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem invrow24 : ∀ j : Fin 33, (∑ l : Fin 33, ATable 24 l * BTable l j) = (if (24 : Fin 33) = j then 1 else 0) := by decide +kernel
theorem invrow25 : ∀ j : Fin 33, (∑ l : Fin 33, ATable 25 l * BTable l j) = (if (25 : Fin 33) = j then 1 else 0) := by decide +kernel
theorem invrow26 : ∀ j : Fin 33, (∑ l : Fin 33, ATable 26 l * BTable l j) = (if (26 : Fin 33) = j then 1 else 0) := by decide +kernel
theorem invrow27 : ∀ j : Fin 33, (∑ l : Fin 33, ATable 27 l * BTable l j) = (if (27 : Fin 33) = j then 1 else 0) := by decide +kernel
end Coverage.Six
