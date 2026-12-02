import EightEvalData
open scoped BigOperators
namespace Coverage.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem invrow20 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 20 l * BTable l j) = (if (20 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow21 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 21 l * BTable l j) = (if (21 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow22 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 22 l * BTable l j) = (if (22 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow23 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 23 l * BTable l j) = (if (23 : Fin 56) = j then 1 else 0) := by decide +kernel
end Coverage.Eight
