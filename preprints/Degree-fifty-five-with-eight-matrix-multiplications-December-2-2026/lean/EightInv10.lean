import EightEvalData
open scoped BigOperators
namespace Coverage.Eight
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem invrow40 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 40 l * BTable l j) = (if (40 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow41 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 41 l * BTable l j) = (if (41 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow42 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 42 l * BTable l j) = (if (42 : Fin 56) = j then 1 else 0) := by decide +kernel
theorem invrow43 : ∀ j : Fin 56, (∑ l : Fin 56, ATable 43 l * BTable l j) = (if (43 : Fin 56) = j then 1 else 0) := by decide +kernel
end Coverage.Eight
