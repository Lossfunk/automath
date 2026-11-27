import FamiliesShared
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Archimedean

open Polynomial
namespace MatrixSign.Optimality
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

local instance : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n:ℝ)) Nat.cast_injective

def P8_9 : RP := C ((2 : ℝ))*X^8 + C (((-128 : ℝ)/9))*X^9 + C (((224 : ℝ)/5))*X^10 + C (((-896 : ℝ)/11))*X^11 + C (((280 : ℝ)/3))*X^12 + C (((-896 : ℝ)/13))*X^13 + C ((32 : ℝ))*X^14 + C (((-128 : ℝ)/15))*X^15 + C ((1 : ℝ))*X^16
lemma P8_9_deriv : (derivative P8_9) = C (16:ℝ)*X^7*(X-1)^8 := by
  apply Polynomial.funext
  intro x
  unfold P8_9
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, zero_mul, zero_add,
    eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
  norm_num
  ring
lemma P8_9_zero : P8_9.eval 0 = 0 := by
  unfold P8_9
  norm_num [eval_add,eval_mul,eval_C,eval_pow]

private lemma U7_8_9 : u7 P8_9 = ((-64 : ℝ)/15) := by
  unfold u7
  skip
  norm_num [P8_9,coeff_add, coeff_C_mul, coeff_X_pow] <;> ring

private lemma U6_8_9 : u6 P8_9 = ((1552 : ℝ)/225) := by
  unfold u6
  simp only [U7_8_9]
  norm_num [P8_9,coeff_add, coeff_C_mul, coeff_X_pow] <;> ring

private lemma U5_8_9 : u5 P8_9 = ((-220736 : ℝ)/43875) := by
  unfold u5
  simp only [U7_8_9,U6_8_9]
  norm_num [P8_9,coeff_add, coeff_C_mul, coeff_X_pow] <;> ring

private lemma U4_8_9 : u4 P8_9 = ((185764 : ℝ)/131625) := by
  unfold u4
  simp only [U7_8_9,U6_8_9,U5_8_9]
  norm_num [P8_9,coeff_add, coeff_C_mul, coeff_X_pow] <;> ring

private lemma U3_8_9 : u3 P8_9 = ((-305728 : ℝ)/108590625) := by
  unfold u3
  simp only [U7_8_9,U6_8_9,U5_8_9,U4_8_9]
  norm_num [P8_9,coeff_add, coeff_C_mul, coeff_X_pow] <;> ring

private lemma U2_8_9 : u2 P8_9 = ((-17736848 : ℝ)/7058390625) := by
  unfold u2
  simp only [U7_8_9,U6_8_9,U5_8_9,U4_8_9,U3_8_9]
  norm_num [P8_9,coeff_add, coeff_C_mul, coeff_X_pow] <;> ring

private lemma U1_8_9 : u1 P8_9 = ((-219326656 : ℝ)/105875859375) := by
  unfold u1
  simp only [U7_8_9,U6_8_9,U5_8_9,U4_8_9,U3_8_9,U2_8_9]
  norm_num [P8_9,coeff_add, coeff_C_mul, coeff_X_pow] <;> ring

lemma I_P8_9 : InvI P8_9 = ((402653078656 : ℝ)/185812133203125) := by
  unfold InvI c7 c8
  simp only [U1_8_9,U2_8_9,U3_8_9,U4_8_9,U5_8_9,U6_8_9,U7_8_9]
  norm_num [P8_9,coeff_add, coeff_C_mul, coeff_X_pow]

lemma no_8_9 {p : RP} (he : Endpoints p 8 9) (hd : p.natDegree ≤ 16)
    (hp : p.coeff 16 = 1) (hn : NormalForm p) : False := by
  have hdv := momentFamily_shape he hd hp (by decide) (by decide) (by decide)
  have ⟨hi,H,hH,hj⟩ := invariants_necessary hn

  rcases hdv with ⟨_,hh⟩ | ⟨h,_⟩
  · have e : p = P8_9 := eq_of_derivative_eval_zero (hh.trans P8_9_deriv.symm) (he.1.trans P8_9_zero.symm)
    rw [e,I_P8_9] at hi
    exact I_8_9_ne hi
  · norm_num at h

end
end MatrixSign.Optimality
