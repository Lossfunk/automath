import EightEvalData
open scoped BigOperators
namespace Coverage.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem invrow4 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 4 l * BTable l j) = (if (4 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow5 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 5 l * BTable l j) = (if (5 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow6 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 6 l * BTable l j) = (if (6 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow7 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 7 l * BTable l j) = (if (7 : Fin 56) = j then 1 else 0) := by decide +kernel
end Coverage.Eight
