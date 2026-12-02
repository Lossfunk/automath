import EightEvalData
open scoped BigOperators
namespace Coverage.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem invrow16 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 16 l * BTable l j) = (if (16 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow17 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 17 l * BTable l j) = (if (17 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow18 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 18 l * BTable l j) = (if (18 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow19 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 19 l * BTable l j) = (if (19 : Fin 56) = j then 1 else 0) := by decide +kernel
end Coverage.Eight
