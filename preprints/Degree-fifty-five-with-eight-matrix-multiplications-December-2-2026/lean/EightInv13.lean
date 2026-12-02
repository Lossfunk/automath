import EightEvalData
open scoped BigOperators
namespace Coverage.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem invrow52 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 52 l * BTable l j) = (if (52 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow53 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 53 l * BTable l j) = (if (53 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow54 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 54 l * BTable l j) = (if (54 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow55 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 55 l * BTable l j) = (if (55 : Fin 56) = j then 1 else 0) := by decide +kernel
end Coverage.Eight
