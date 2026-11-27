import FamiliesShared
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Archimedean

open Polynomial
namespace MatrixSign.Optimality
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

local instance : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n:ℝ)) Nat.cast_injective

def P8_8 (t : ℝ) : RP := C ((0 : ℝ) + (-2 : ℝ)*t)*X^8 + C (((-16 : ℝ)/9) + ((112 : ℝ)/9)*t)*X^9 + C (((56 : ℝ)/5) + ((-168 : ℝ)/5)*t)*X^10 + C (((-336 : ℝ)/11) + ((560 : ℝ)/11)*t)*X^11 + C (((140 : ℝ)/3) + ((-140 : ℝ)/3)*t)*X^12 + C (((-560 : ℝ)/13) + ((336 : ℝ)/13)*t)*X^13 + C ((24 : ℝ) + (-8 : ℝ)*t)*X^14 + C (((-112 : ℝ)/15) + ((16 : ℝ)/15)*t)*X^15 + C ((1 : ℝ))*X^16
lemma P8_8_deriv (t : ℝ) : (derivative (P8_8 t)) = C (16:ℝ)*X^7*(X-1)^7*(X+C t) := by
  apply Polynomial.funext
  intro x
  unfold P8_8
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, zero_mul, zero_add,
    eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
  norm_num
  ring
lemma P8_8_zero (t : ℝ) : (P8_8 t).eval 0 = 0 := by
  unfold P8_8
  norm_num [eval_add,eval_mul,eval_C,eval_pow]

private lemma U7_8_8 (t : ℝ) : u7 (P8_8 t) = ((-56 : ℝ)/15) + ((8 : ℝ)/15)*t^1 := by
  unfold u7
  skip
  simp only [P8_8,coeff_add, coeff_C_mul, coeff_X_pow]
  norm_num <;> ring

private lemma U6_8_8 (t : ℝ) : u6 (P8_8 t) = ((1132 : ℝ)/225) + ((-452 : ℝ)/225)*t^1 + ((-32 : ℝ)/225)*t^2 := by
  unfold u6
  simp only [U7_8_8]
  simp only [P8_8,coeff_add, coeff_C_mul, coeff_X_pow]
  norm_num <;> ring

private lemma U5_8_8 (t : ℝ) : u5 (P8_8 t) = ((-120904 : ℝ)/43875) + ((40072 : ℝ)/14625)*t^1 + ((608 : ℝ)/1125)*t^2 + ((256 : ℝ)/3375)*t^3 := by
  unfold u5
  simp only [U7_8_8,U6_8_8]
  simp only [P8_8,coeff_add, coeff_C_mul, coeff_X_pow]
  norm_num <;> ring

private lemma U4_8_8 (t : ℝ) : u4 (P8_8 t) = ((51274 : ℝ)/131625) + ((-15466 : ℝ)/10125)*t^1 + ((-32728 : ℝ)/43875)*t^2 + ((-2944 : ℝ)/10125)*t^3 + ((-512 : ℝ)/10125)*t^4 := by
  unfold u4
  simp only [U7_8_8,U6_8_8,U5_8_8]
  simp only [P8_8,coeff_add, coeff_C_mul, coeff_X_pow]
  norm_num <;> ring

private lemma U3_8_8 (t : ℝ) : u3 (P8_8 t) = ((4945528 : ℝ)/108590625) + ((4848296 : ℝ)/21718125)*t^1 + ((835504 : ℝ)/1974375)*t^2 + ((801728 : ℝ)/1974375)*t^3 + ((29696 : ℝ)/151875)*t^4 + ((28672 : ℝ)/759375)*t^5 := by
  unfold u3
  simp only [U7_8_8,U6_8_8,U5_8_8,U4_8_8]
  simp only [P8_8,coeff_add, coeff_C_mul, coeff_X_pow]
  norm_num <;> ring

private lemma U2_8_8 (t : ℝ) : u2 (P8_8 t) = ((94460692 : ℝ)/7058390625) + ((63797588 : ℝ)/2352796875)*t^1 + ((-30086392 : ℝ)/470559375)*t^2 + ((-2313632 : ℝ)/9871875)*t^3 + ((-909056 : ℝ)/3290625)*t^4 + ((-186368 : ℝ)/1265625)*t^5 + ((-114688 : ℝ)/3796875)*t^6 := by
  unfold u2
  simp only [U7_8_8,U6_8_8,U5_8_8,U4_8_8,U3_8_8]
  simp only [P8_8,coeff_add, coeff_C_mul, coeff_X_pow]
  norm_num <;> ring

private lemma U1_8_8 (t : ℝ) : u1 (P8_8 t) = ((571041496 : ℝ)/105875859375) + ((77626264 : ℝ)/9625078125)*t^1 + ((-25710352 : ℝ)/3208359375)*t^2 + ((775133696 : ℝ)/21175171875)*t^3 + ((24015104 : ℝ)/148078125)*t^4 + ((51939328 : ℝ)/246796875)*t^5 + ((6766592 : ℝ)/56953125)*t^6 + ((1441792 : ℝ)/56953125)*t^7 := by
  unfold u1
  simp only [U7_8_8,U6_8_8,U5_8_8,U4_8_8,U3_8_8,U2_8_8]
  simp only [P8_8,coeff_add, coeff_C_mul, coeff_X_pow]
  norm_num <;> ring

lemma I_P8_8 (t : ℝ) : ((185812133203125 : ℝ)/16)*InvI (P8_8 t) = I8_8 t := by
  unfold InvI c7 c8
  simp only [U1_8_8,U2_8_8,U3_8_8,U4_8_8,U5_8_8,U6_8_8,U7_8_8]
  simp only [P8_8,coeff_add, coeff_C_mul, coeff_X_pow]
  norm_num
  unfold I8_8
  ring

lemma P8_8_eval1 : (P8_8 (-1/2)).eval 1 = 0 := by norm_num [P8_8,eval_add,eval_mul,eval_C,eval_pow]
lemma no_8_8 {p : RP} (he : Endpoints p 8 8) (hd : p.natDegree ≤ 16)
    (hp : p.coeff 16 = 1) (hn : NormalForm p) : False := by
  have hdv := momentFamily_shape he hd hp (by decide) (by decide) (by decide)
  have ⟨hi,H,hH,hj⟩ := invariants_necessary hn

  rcases hdv with ⟨h,_⟩ | ⟨_,t,ht⟩
  · norm_num at h
  have heq : p = P8_8 t := eq_of_derivative_eval_zero (ht.trans (P8_8_deriv t).symm) (he.1.trans (P8_8_zero t).symm)
  rw [heq] at hi hj
  have hii := I_P8_8 t
  rw [hi,mul_zero] at hii

  have ht' := I8_8_root t hii.symm
  have hne := he.2.1
  rw [heq,ht',P8_8_eval1] at hne
  exact hne rfl


end
end MatrixSign.Optimality
