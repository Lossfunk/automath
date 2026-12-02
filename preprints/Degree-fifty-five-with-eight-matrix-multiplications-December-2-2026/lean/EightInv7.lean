import EightEvalData
open scoped BigOperators
namespace Coverage.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem invrow28 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 28 l * BTable l j) = (if (28 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow29 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 29 l * BTable l j) = (if (29 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow30 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 30 l * BTable l j) = (if (30 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow31 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 31 l * BTable l j) = (if (31 : Fin 56) = j then 1 else 0) := by decide +kernel
end Coverage.Eight
