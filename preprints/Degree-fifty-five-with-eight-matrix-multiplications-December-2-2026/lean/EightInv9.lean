import EightEvalData
open scoped BigOperators
namespace Coverage.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem invrow36 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 36 l * BTable l j) = (if (36 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow37 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 37 l * BTable l j) = (if (37 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow38 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 38 l * BTable l j) = (if (38 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow39 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 39 l * BTable l j) = (if (39 : Fin 56) = j then 1 else 0) := by decide +kernel
end Coverage.Eight
