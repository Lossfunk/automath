import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Gain

def quadratic {K : Type*} [CommSemiring K] (a b c z : K) :=
  a*z^2 + b*z + c

theorem quadratic_scale {K : Type*} [CommSemiring K] (a b c z s : K) :
    quadratic (s*a) (s*b) (s*c) z = s * quadratic a b c z := by
  unfold quadratic
  ring

theorem scale_roots {K : Type*} [Field K] (a b c z s : K) (hs : s ≠ 0) :
    quadratic (s*a) (s*b) (s*c) z = 0 ↔ quadratic a b c z = 0 := by
  rw [quadratic_scale, mul_eq_zero]
  simp [hs]

/-- Scaling each section changes only the separate global gain. -/
theorem cascade {K I : Type*} [Field K] (idx : Finset I) (a b s : I → K) :
    (∏ i ∈ idx, (s i * a i)/b i) =
      (∏ i ∈ idx, s i) * (∏ i ∈ idx, a i / b i) := by
  simp only [mul_div_assoc, Finset.prod_mul_distrib]

theorem center_map {K : Type*} [Field K] (s w d : K)
    (h : s^2 + w^2 = 0) : (s^2+w^2)/(d*s) = 0 := by simp [h]

end Gain
#print axioms Gain.scale_roots
#print axioms Gain.cascade
#print axioms Gain.center_map
