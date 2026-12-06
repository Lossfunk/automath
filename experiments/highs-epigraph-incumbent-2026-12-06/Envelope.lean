import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-- An affine difference on an interval is bounded below by its endpoint minimum. -/
theorem affine_min (a x l u : ℚ) (hl : l ≤ x) (hu : x ≤ u) :
    min (a*l) (a*u) ≤ a*x := by
  by_cases ha : 0 ≤ a
  · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_left hl ha)
  · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_left hu (le_of_not_ge ha))

/-- A box-wide affine dominance certificate proves deletion preserves feasibility. -/
theorem dominates_box (a b c aa bb cc x y lx ux ly uy e : ℚ)
    (xl : lx ≤ x) (xu : x ≤ ux) (yl : ly ≤ y) (yu : y ≤ uy)
    (guard : 0 ≤ min ((aa-a)*lx) ((aa-a)*ux) +
          min ((bb-b)*ly) ((bb-b)*uy) + (cc-c))
    (witness : aa*x + bb*y + cc ≤ e) : a*x + b*y + c ≤ e := by
  have h1 := affine_min (aa-a) x lx ux xl xu
  have h2 := affine_min (bb-b) y ly uy yl yu
  linarith

/-- Removing a lower-bound epigraph row with a retained witness is exact. -/
theorem remove_row (weak strong e : ℚ) (h : weak ≤ strong) :
    (weak ≤ e ∧ strong ≤ e) ↔ strong ≤ e :=
  ⟨And.right, fun hs => ⟨h.trans hs, hs⟩⟩

#print axioms affine_min
#print axioms dominates_box
#print axioms remove_row

/-- With no upper bound on an epigraph coordinate, repairing to max(old,
required) keeps the old lower bounds and satisfies the new one. -/
theorem repair_epigraph (old required lower : ℚ) (h : lower ≤ old) :
    lower ≤ max old required ∧ required ≤ max old required :=
  ⟨h.trans (le_max_left ..), le_max_right ..⟩

/-- A relaxed lower bound and a repaired feasible value sandwich the optimum. -/
theorem sandwich (relax original feasible : ℚ)
    (h1 : relax ≤ original) (h2 : original ≤ feasible) :
    0 ≤ feasible - original ∧ feasible - original ≤ feasible - relax := by
  constructor <;> linarith

#print axioms repair_epigraph
#print axioms sandwich
