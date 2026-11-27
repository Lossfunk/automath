import FamiliesShared
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Archimedean

open Polynomial
namespace MatrixSign.Optimality
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

local instance : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n:ℝ)) Nat.cast_injective

def P7_9 (t : ℝ) : RP := C ((0 : ℝ) + ((16 : ℝ)/7)*t)*X^7 + C ((2 : ℝ) + (-16 : ℝ)*t)*X^8 + C (((-128 : ℝ)/9) + ((448 : ℝ)/9)*t)*X^9 + C (((224 : ℝ)/5) + ((-448 : ℝ)/5)*t)*X^10 + C (((-896 : ℝ)/11) + ((1120 : ℝ)/11)*t)*X^11 + C (((280 : ℝ)/3) + ((-224 : ℝ)/3)*t)*X^12 + C (((-896 : ℝ)/13) + ((448 : ℝ)/13)*t)*X^13 + C ((32 : ℝ) + ((-64 : ℝ)/7)*t)*X^14 + C (((-128 : ℝ)/15) + ((16 : ℝ)/15)*t)*X^15 + C ((1 : ℝ))*X^16
lemma P7_9_deriv (t : ℝ) : (derivative (P7_9 t)) = C (16:ℝ)*X^6*(X-1)^8*(X+C t) := by
  apply Polynomial.funext
  intro x
  unfold P7_9
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, zero_mul, zero_add,
    eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
  norm_num
  ring
lemma P7_9_zero (t : ℝ) : (P7_9 t).eval 0 = 0 := by
  unfold P7_9
  norm_num [eval_add,eval_mul,eval_C,eval_pow]

private lemma U7_7_9 (t : ℝ) : u7 (P7_9 t) = ((-64 : ℝ)/15) + ((8 : ℝ)/15)*t^1 := by
  unfold u7
  skip
  simp only [P7_9,coeff_add, coeff_C_mul, coeff_X_pow]
  norm_num <;> ring

private lemma U6_7_9 (t : ℝ) : u6 (P7_9 t) = ((1552 : ℝ)/225) + ((-3616 : ℝ)/1575)*t^1 + ((-32 : ℝ)/225)*t^2 := by
  unfold u6
  simp only [U7_7_9]
  simp only [P7_9,coeff_add, coeff_C_mul, coeff_X_pow]
  norm_num <;> ring

private lemma U5_7_9 (t : ℝ) : u5 (P7_9 t) = ((-220736 : ℝ)/43875) + ((384544 : ℝ)/102375)*t^1 + ((4864 : ℝ)/7875)*t^2 + ((256 : ℝ)/3375)*t^3 := by
  unfold u5
  simp only [U7_7_9,U6_7_9]
  simp only [P7_9,coeff_add, coeff_C_mul, coeff_X_pow]
  norm_num <;> ring

private lemma U4_7_9 (t : ℝ) : u4 (P7_9 t) = ((185764 : ℝ)/131625) + ((-2567984 : ℝ)/921375)*t^1 + ((-2198272 : ℝ)/2149875)*t^2 + ((-23552 : ℝ)/70875)*t^3 + ((-512 : ℝ)/10125)*t^4 := by
  unfold u4
  simp only [U7_7_9,U6_7_9,U5_7_9]
  simp only [P7_9,coeff_add, coeff_C_mul, coeff_X_pow]
  norm_num <;> ring

private lemma U3_7_9 (t : ℝ) : u3 (P7_9 t) = ((-305728 : ℝ)/108590625) + ((17471216 : ℝ)/21718125)*t^1 + ((74651264 : ℝ)/96744375)*t^2 + ((53844992 : ℝ)/96744375)*t^3 + ((237568 : ℝ)/1063125)*t^4 + ((28672 : ℝ)/759375)*t^5 := by
  unfold u3
  simp only [U7_7_9,U6_7_9,U5_7_9,U4_7_9]
  simp only [P7_9,coeff_add, coeff_C_mul, coeff_X_pow]
  norm_num <;> ring

private lemma U2_7_9 (t : ℝ) : u2 (P7_9 t) = ((-17736848 : ℝ)/7058390625) + ((-1677152 : ℝ)/499078125)*t^1 + ((-5281351168 : ℝ)/23057409375)*t^2 + ((-1446045184 : ℝ)/3386053125)*t^3 + ((-753664 : ℝ)/1990625)*t^4 + ((-212992 : ℝ)/1265625)*t^5 + ((-114688 : ℝ)/3796875)*t^6 := by
  unfold u2
  simp only [U7_7_9,U6_7_9,U5_7_9,U4_7_9,U3_7_9]
  simp only [P7_9,coeff_add, coeff_C_mul, coeff_X_pow]
  norm_num <;> ring

private lemma U1_7_9 (t : ℝ) : u1 (P7_9 t) = ((-219326656 : ℝ)/105875859375) + ((-2067392032 : ℝ)/741131015625)*t^1 + ((2693404928 : ℝ)/1729305703125)*t^2 + ((946474316288 : ℝ)/7263083953125)*t^3 + ((14998786048 : ℝ)/50790796875)*t^4 + ((498221056 : ℝ)/1727578125)*t^5 + ((7733248 : ℝ)/56953125)*t^6 + ((1441792 : ℝ)/56953125)*t^7 := by
  unfold u1
  simp only [U7_7_9,U6_7_9,U5_7_9,U4_7_9,U3_7_9,U2_7_9]
  simp only [P7_9,coeff_add, coeff_C_mul, coeff_X_pow]
  norm_num <;> ring

lemma I_P7_9 (t : ℝ) : ((63733561688671875 : ℝ)/128)*InvI (P7_9 t) = I7_9 t := by
  unfold InvI c7 c8
  simp only [U1_7_9,U2_7_9,U3_7_9,U4_7_9,U5_7_9,U6_7_9,U7_7_9]
  simp only [P7_9,coeff_add, coeff_C_mul, coeff_X_pow]
  norm_num
  unfold I7_9
  ring

lemma J_P7_9 (t H : ℝ) : InvJ (P7_9 t) H = j0 t + j1 t*H + j2 t*H^2 := by
  unfold InvJ bb aa D3 D4 D5 D6 ww u0 c8
  simp only [U1_7_9,U2_7_9,U3_7_9,U4_7_9,U5_7_9,U6_7_9,U7_7_9]
  simp only [P7_9,coeff_add, coeff_C_mul, coeff_X_pow]
  norm_num
  unfold j0 j1 j2
  ring
lemma no_7_9 {p : RP} (he : Endpoints p 7 9) (hd : p.natDegree ≤ 16)
    (hp : p.coeff 16 = 1) (hn : NormalForm p) : False := by
  have hdv := momentFamily_shape he hd hp (by decide) (by decide) (by decide)
  have ⟨hi,H,hH,hj⟩ := invariants_necessary hn

  rcases hdv with ⟨h,_⟩ | ⟨_,t,ht⟩
  · norm_num at h
  have heq : p = P7_9 t := eq_of_derivative_eval_zero (ht.trans (P7_9_deriv t).symm) (he.1.trans (P7_9_zero t).symm)
  rw [heq] at hi hj
  have hii := I_P7_9 t
  rw [hi,mul_zero] at hii

  rw [J_P7_9] at hj
  exact (J7_9_negative t H hii.symm hH).ne hj

end
end MatrixSign.Optimality
