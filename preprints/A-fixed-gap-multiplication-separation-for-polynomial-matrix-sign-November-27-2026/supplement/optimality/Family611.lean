import FamiliesShared
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Archimedean

open Polynomial
namespace MatrixSign.Optimality
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

local instance : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n:ℝ)) Nat.cast_injective

def P6_11 : RP := C (((8 : ℝ)/3))*X^6 + C (((-160 : ℝ)/7))*X^7 + C ((90 : ℝ))*X^8 + C (((-640 : ℝ)/3))*X^9 + C ((336 : ℝ))*X^10 + C (((-4032 : ℝ)/11))*X^11 + C ((280 : ℝ))*X^12 + C (((-1920 : ℝ)/13))*X^13 + C (((360 : ℝ)/7))*X^14 + C (((-32 : ℝ)/3))*X^15 + C ((1 : ℝ))*X^16
lemma P6_11_deriv : (derivative P6_11) = C (16:ℝ)*X^5*(X-1)^10 := by
  apply Polynomial.funext
  intro x
  unfold P6_11
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, zero_mul, zero_add,
    eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
  norm_num
  ring
lemma P6_11_zero : P6_11.eval 0 = 0 := by
  unfold P6_11
  norm_num [eval_add,eval_mul,eval_C,eval_pow]

private lemma U7_6_11 : u7 P6_11 = ((-16 : ℝ)/3) := by
  unfold u7
  skip
  norm_num [P6_11,coeff_add, coeff_C_mul, coeff_X_pow] <;> ring

private lemma U6_6_11 : u6 P6_11 = ((724 : ℝ)/63) := by
  unfold u6
  simp only [U7_6_11]
  norm_num [P6_11,coeff_add, coeff_C_mul, coeff_X_pow] <;> ring

private lemma U5_6_11 : u5 P6_11 = ((-30848 : ℝ)/2457) := by
  unfold u5
  simp only [U7_6_11,U6_6_11]
  norm_num [P6_11,coeff_add, coeff_C_mul, coeff_X_pow] <;> ring

private lemma U4_6_11 : u4 P6_11 = ((361460 : ℝ)/51597) := by
  unfold u4
  simp only [U7_6_11,U6_6_11,U5_6_11]
  norm_num [P6_11,coeff_add, coeff_C_mul, coeff_X_pow] <;> ring

private lemma U3_6_11 : u3 P6_11 = ((-2768224 : ℝ)/1702701) := by
  unfold u3
  simp only [U7_6_11,U6_6_11,U5_6_11,U4_6_11]
  norm_num [P6_11,coeff_add, coeff_C_mul, coeff_X_pow] <;> ring

private lemma U2_6_11 : u2 P6_11 = ((967432 : ℝ)/154945791) := by
  unfold u2
  simp only [U7_6_11,U6_6_11,U5_6_11,U4_6_11,U3_6_11]
  norm_num [P6_11,coeff_add, coeff_C_mul, coeff_X_pow] <;> ring

private lemma U1_6_11 : u1 P6_11 = ((2166848 : ℝ)/464837373) := by
  unfold u1
  simp only [U7_6_11,U6_6_11,U5_6_11,U4_6_11,U3_6_11,U2_6_11]
  norm_num [P6_11,coeff_add, coeff_C_mul, coeff_X_pow] <;> ring

lemma I_P6_11 : InvI P6_11 = ((-540081280 : ℝ)/163157917923) := by
  unfold InvI c7 c8
  simp only [U1_6_11,U2_6_11,U3_6_11,U4_6_11,U5_6_11,U6_6_11,U7_6_11]
  norm_num [P6_11,coeff_add, coeff_C_mul, coeff_X_pow]

lemma no_6_11 {p : RP} (he : Endpoints p 6 11) (hd : p.natDegree ≤ 16)
    (hp : p.coeff 16 = 1) (hn : NormalForm p) : False := by
  have hdv := momentFamily_shape he hd hp (by decide) (by decide) (by decide)
  have ⟨hi,H,hH,hj⟩ := invariants_necessary hn

  rcases hdv with ⟨_,hh⟩ | ⟨h,_⟩
  · have e : p = P6_11 := eq_of_derivative_eval_zero (hh.trans P6_11_deriv.symm) (he.1.trans P6_11_zero.symm)
    rw [e,I_P6_11] at hi
    exact I_6_11_ne hi
  · norm_num at h

end
end MatrixSign.Optimality
