import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace OrderedStops
variable {ι α : Type*} [Fintype ι] [AddCommMonoid α] [LinearOrder α] [IsOrderedCancelAddMonoid α]
variable {P : Type*}

/-- A feasible vector of row minima solves the constrained objective. -/
theorem ordered_minima
    (cost : ι → P → α) (feasible : (ι → P) → Prop)
    (p : ι → P) (hp : feasible p) (hmin : ∀ i q, cost i (p i) ≤ cost i q) :
    feasible p ∧ ∀ q, feasible q →
      (∑ i, cost i (p i)) ≤ ∑ i, cost i (q i) := by
  exact ⟨hp, fun q _ => Finset.sum_le_sum fun i _ => hmin i (q i)⟩

/-- Any placement that differs in a row with a strict cost gap loses. -/
theorem strict_loss
    (cost : ι → P → α) (p q : ι → P)
    (hmin : ∀ i, cost i (p i) ≤ cost i (q i))
    (j : ι) (hj : cost j (p j) < cost j (q j)) :
    (∑ i, cost i (p i)) < ∑ i, cost i (q i) :=
  Finset.sum_lt_sum (fun i _ => hmin i) ⟨j, Finset.mem_univ j, hj⟩

end OrderedStops
#print axioms OrderedStops.ordered_minima
#print axioms OrderedStops.strict_loss
