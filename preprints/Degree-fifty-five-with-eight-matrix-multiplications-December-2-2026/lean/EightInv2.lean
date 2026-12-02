import EightEvalData
open scoped BigOperators
namespace Coverage.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem invrow8 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 8 l * BTable l j) = (if (8 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow9 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 9 l * BTable l j) = (if (9 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow10 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 10 l * BTable l j) = (if (10 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow11 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 11 l * BTable l j) = (if (11 : Fin 56) = j then 1 else 0) := by decide +kernel
end Coverage.Eight
