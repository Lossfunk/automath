import EightEvalData
open scoped BigOperators
namespace Coverage.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem invrow44 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 44 l * BTable l j) = (if (44 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow45 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 45 l * BTable l j) = (if (45 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow46 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 46 l * BTable l j) = (if (46 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow47 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 47 l * BTable l j) = (if (47 : Fin 56) = j then 1 else 0) := by decide +kernel
end Coverage.Eight
