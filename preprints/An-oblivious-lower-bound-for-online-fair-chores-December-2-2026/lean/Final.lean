import Rate
import Repair
import Offline

open scoped BigOperators
namespace ObliviousChores

theorem exact_agent_count (s : ℕ) :
    Fintype.card (Fin (blockCard s) × Agent s) = agentCount s := by
  simp [Agent,agentCount,Fintype.card_prod,mul_comm]

theorem beyond_constant_randomized {E : Type*} [Fintype E] {s : ℕ}
    (hs : 2≤s) (α : ℝ) (hα : 0≤α)
    (hlt : α < Real.log (agentCount s)/(6*Real.log (Real.log (agentCount s))))
    (weights : E → ℝ) (hw : ∀ e, 0≤weights e) (ht : ∑ e, weights e=1)
    (pol : E → Policy s) :
    ∃ a : Input (Draw s) (blockCard s), robustSuccess α weights pol a ≤ (1:ℝ)/2 :=
  hard_half (by omega) α hα (by linarith [hlt.trans_le (log_rate s hs)]) weights hw ht pol

end ObliviousChores
#print axioms ObliviousChores.beyond_constant_randomized
#print axioms ObliviousChores.exact_agent_count
#print axioms ObliviousChores.averaged_resilient_bound
#print axioms ObliviousChores.offline_exact
