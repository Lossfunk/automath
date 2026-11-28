import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Leaderboard

/-- Shifted Legendre energy estimate, stated without reference to a library of orthogonal
polynomials. Only the differential equation and squared endpoint bounds are needed. -/
theorem shiftedEnergy_abs_le_one {f g h : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (h x) x)
    (hode : ∀ x, x * (1 - x) * h x + (1 - 2 * x) * g x + a * f x = 0)
    (h0 : f 0 ^ 2 ≤ 1) (h1 : f 1 ^ 2 ≤ 1) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ 1 := by
  let E (x : ℝ) := a * f x ^ 2 + x * (1 - x) * g x ^ 2
  have hE (x : ℝ) : HasDerivAt E ((2 * x - 1) * g x ^ 2) x := by
    have hq := (hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub (1 : ℝ))
    have hsum := (((hf x).pow 2).const_mul a).add (hq.mul ((hg x).pow 2))
    convert hsum using 1
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one]
    linear_combination -2 * g x * hode x
  have hcon : Continuous E := continuous_iff_continuousAt.mpr fun x => (hE x).continuousAt
  have hdiff : Differentiable ℝ E := fun x => (hE x).differentiableAt
  have hleft : AntitoneOn E (Set.Icc 0 (1 / 2 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..) hcon.continuousOn hdiff.differentiableOn
    intro x hx
    have hxx := interior_subset hx
    rw [(hE x).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hxx.2]) (sq_nonneg _)
  have hright : MonotoneOn E (Set.Icc (1 / 2 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hcon.continuousOn hdiff.differentiableOn
    intro x hx
    have hxx := interior_subset hx
    rw [(hE x).deriv]
    exact mul_nonneg (by linarith [hxx.1]) (sq_nonneg _)
  intro x hx
  have ub : E x ≤ a := by
    by_cases hl : x ≤ 1 / 2
    · have hb := hleft (show (0 : ℝ) ∈ Set.Icc 0 (1 / 2) by norm_num)
        (show x ∈ Set.Icc 0 (1 / 2) from ⟨hx.1, hl⟩) hx.1
      exact hb.trans (by simpa [E] using mul_le_mul_of_nonneg_left h0 ha.le)
    · have hb := hright (show x ∈ Set.Icc (1 / 2) 1 from ⟨(le_of_not_ge hl), hx.2⟩)
        (show (1 : ℝ) ∈ Set.Icc (1 / 2) 1 by norm_num) hx.2
      exact hb.trans (by simpa [E] using mul_le_mul_of_nonneg_left h1 ha.le)
  have lb : a * f x ^ 2 ≤ E x :=
    le_add_of_nonneg_right (mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (sq_nonneg _))
  have hsq : f x ^ 2 ≤ 1 := (mul_le_mul_left ha).mp (by simpa using lb.trans ub)
  rw [abs_le]
  constructor <;> nlinarith

end Leaderboard

#print axioms Leaderboard.shiftedEnergy_abs_le_one
