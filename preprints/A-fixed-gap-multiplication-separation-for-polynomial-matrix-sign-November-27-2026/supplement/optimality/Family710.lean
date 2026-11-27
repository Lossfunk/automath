import FamiliesShared
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Archimedean

open Polynomial
namespace MatrixSign.Optimality
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

local instance : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n:ℝ)) Nat.cast_injective

def P7_10 : RP := C (((-16 : ℝ)/7))*X^7 + C ((18 : ℝ))*X^8 + C ((-64 : ℝ))*X^9 + C (((672 : ℝ)/5))*X^10 + C (((-2016 : ℝ)/11))*X^11 + C ((168 : ℝ))*X^12 + C (((-1344 : ℝ)/13))*X^13 + C (((288 : ℝ)/7))*X^14 + C (((-48 : ℝ)/5))*X^15 + C ((1 : ℝ))*X^16
lemma P7_10_deriv : (derivative P7_10) = C (16:ℝ)*X^6*(X-1)^9 := by
  apply Polynomial.funext
  intro x
  unfold P7_10
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, zero_mul, zero_add,
    eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
  norm_num
  ring
lemma P7_10_zero : P7_10.eval 0 = 0 := by
  unfold P7_10
  norm_num [eval_add,eval_mul,eval_C,eval_pow]

private lemma U7_7_10 : u7 P7_10 = ((-24 : ℝ)/5) := by
  unfold u7
  skip
  norm_num [P7_10,coeff_add, coeff_C_mul, coeff_X_pow] <;> ring

private lemma U6_7_10 : u6 P7_10 = ((1584 : ℝ)/175) := by
  unfold u6
  simp only [U7_7_10]
  norm_num [P7_10,coeff_add, coeff_C_mul, coeff_X_pow] <;> ring

private lemma U5_7_10 : u5 P7_10 = ((-93792 : ℝ)/11375) := by
  unfold u5
  simp only [U7_7_10,U6_7_10]
  norm_num [P7_10,coeff_add, coeff_C_mul, coeff_X_pow] <;> ring

private lemma U4_7_10 : u4 P7_10 = ((275316 : ℝ)/79625) := by
  unfold u4
  simp only [U7_7_10,U6_7_10,U5_7_10]
  norm_num [P7_10,coeff_add, coeff_C_mul, coeff_X_pow] <;> ring

private lemma U3_7_10 : u3 P7_10 = ((-8901072 : ℝ)/21896875) := by
  unfold u3
  simp only [U7_7_10,U6_7_10,U5_7_10,U4_7_10]
  norm_num [P7_10,coeff_add, coeff_C_mul, coeff_X_pow] <;> ring

private lemma U2_7_10 : u2 P7_10 = ((-415141872 : ℝ)/9963078125) := by
  unfold u2
  simp only [U7_7_10,U6_7_10,U5_7_10,U4_7_10,U3_7_10]
  norm_num [P7_10,coeff_add, coeff_C_mul, coeff_X_pow] <;> ring

private lemma U1_7_10 : u1 P7_10 = ((-530925344 : ℝ)/49815390625) := by
  unfold u1
  simp only [U7_7_10,U6_7_10,U5_7_10,U4_7_10,U3_7_10,U2_7_10]
  norm_num [P7_10,coeff_add, coeff_C_mul, coeff_X_pow] <;> ring

lemma I_P7_10 : InvI P7_10 = ((7110209408 : ℝ)/3238000390625) := by
  unfold InvI c7 c8
  simp only [U1_7_10,U2_7_10,U3_7_10,U4_7_10,U5_7_10,U6_7_10,U7_7_10]
  norm_num [P7_10,coeff_add, coeff_C_mul, coeff_X_pow]

lemma no_7_10 {p : RP} (he : Endpoints p 7 10) (hd : p.natDegree ≤ 16)
    (hp : p.coeff 16 = 1) (hn : NormalForm p) : False := by
  have hdv := momentFamily_shape he hd hp (by decide) (by decide) (by decide)
  have ⟨hi,H,hH,hj⟩ := invariants_necessary hn

  rcases hdv with ⟨_,hh⟩ | ⟨h,_⟩
  · have e : p = P7_10 := eq_of_derivative_eval_zero (hh.trans P7_10_deriv.symm) (he.1.trans P7_10_zero.symm)
    rw [e,I_P7_10] at hi
    exact I_7_10_ne hi
  · norm_num at h

end
end MatrixSign.Optimality
