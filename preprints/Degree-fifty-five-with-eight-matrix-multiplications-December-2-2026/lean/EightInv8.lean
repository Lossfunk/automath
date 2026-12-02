import EightEvalData
open scoped BigOperators
namespace Coverage.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem invrow32 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 32 l * BTable l j) = (if (32 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow33 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 33 l * BTable l j) = (if (33 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow34 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 34 l * BTable l j) = (if (34 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow35 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 35 l * BTable l j) = (if (35 : Fin 56) = j then 1 else 0) := by decide +kernel
end Coverage.Eight
