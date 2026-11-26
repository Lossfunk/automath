import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace GaussianWeightTangent
open Real
noncomputable def invWeight (m : ℝ) : ℝ := 2 + exp m + exp (-m)
noncomputable def logSlope (m : ℝ) : ℝ := (exp m - exp (-m)) / invWeight m

lemma invWeight_pos (m : ℝ) : 0 < invWeight m := by
  unfold invWeight
  positivity

lemma slope_abs_le (m : ℝ) : |logSlope m| ≤ 1 := by
  unfold logSlope
  rw [abs_div,abs_of_pos (invWeight_pos m), div_le_one (invWeight_pos m)]
  apply abs_le.mpr
  unfold invWeight
  constructor <;> linarith only [exp_pos m,exp_pos (-m)]

/-- Exponential tangent bound for reciprocal Bernoulli logistic information,
proved by three applications of exp x ≥ 1+x and no differentiation. -/
theorem invWeight_tangent (m x : ℝ) :
    invWeight m * exp (logSlope m * (x-m)) ≤ invWeight x := by
  let d := x-m
  let b := logSlope m * d
  have T₀ := mul_le_mul_of_nonneg_left (add_one_le_exp (-b)) (by norm_num : (0:ℝ)≤2)
  have T₁ := mul_le_mul_of_nonneg_left (add_one_le_exp (d-b)) (exp_pos m).le
  have T₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (-d-b)) (exp_pos (-m)).le
  have E₁ : exp m * exp (d-b) = exp x * exp (-b) := by
    rw [← exp_add, ← exp_add]
    congr 1
    dsimp [d]
    ring
  have E₂ : exp (-m) * exp (-d-b) = exp (-x) * exp (-b) := by
    rw [← exp_add, ← exp_add]
    congr 1
    dsimp [d]
    ring
  rw [E₁] at T₁
  rw [E₂] at T₂
  have hlin : 2*(-b+1)+exp m*(d-b+1)+exp (-m)*(-d-b+1) = invWeight m := by
    dsimp [b, logSlope]
    have h : invWeight m ≠ 0 := (invWeight_pos m).ne'
    field_simp
    unfold invWeight
    ring
  have H : invWeight m ≤ invWeight x * exp (-b) := by
    calc
      invWeight m = _ := hlin.symm
      _ ≤ 2*exp (-b)+exp x*exp (-b)+exp (-x)*exp (-b) :=
        add_le_add (add_le_add T₀ T₁) T₂
      _ = _ := by unfold invWeight; ring
  have K := mul_le_mul_of_nonneg_right H (exp_pos b).le
  have hex : exp (-b) * exp b = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  rwa [mul_assoc,hex,mul_one] at K

theorem weight_upper (m x : ℝ) :
    (invWeight x)⁻¹ ≤ (invWeight m)⁻¹ * exp (-(logSlope m * (x-m))) := by
  have h := invWeight_tangent m x
  have H := inv_le_inv₀ (invWeight_pos x) (mul_pos (invWeight_pos m) (exp_pos (logSlope m * (x-m))))
  have := H.mpr h
  rwa [mul_inv, ← exp_neg] at this

#print axioms slope_abs_le
#print axioms weight_upper
end GaussianWeightTangent
