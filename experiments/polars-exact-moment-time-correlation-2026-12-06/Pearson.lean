import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped BigOperators
/-- Multiply both centered coordinates by the window length to avoid
    division by the mean. The common factors cancel when forming Pearson. -/
theorem centered_cross_moment {ι : Type*} (W : Finset ι) (n : Int)
    (x y : ι → Int) (hn : n = W.card) :
    let sx := ∑ i ∈ W, x i
    let sy := ∑ i ∈ W, y i
    (∑ i ∈ W, (n*x i-sx)*(n*y i-sy)) =
      n*(n*(∑ i ∈ W, x i*y i)-sx*sy) := by
  dsimp only
  let sx := ∑ i ∈ W, x i
  let sy := ∑ i ∈ W, y i
  change (∑ i ∈ W, (n*x i-sx)*(n*y i-sy)) = _
  have h : ∀ i, (n*x i-sx)*(n*y i-sy) =
      n*n*(x i*y i) - (n*sy*x i+n*sx*y i) + sx*sy := by intros; ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, ← hn]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  dsimp [sx, sy]
  ring

#print axioms centered_cross_moment
