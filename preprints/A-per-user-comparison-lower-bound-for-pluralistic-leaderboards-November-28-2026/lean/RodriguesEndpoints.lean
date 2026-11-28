import RodriguesODE
import Energy
import Mathlib.Analysis.Calculus.Deriv.Polynomial

noncomputable section
open Polynomial
open scoped Polynomial
namespace Leaderboard

theorem D_zero_factor (i q : ℕ) (hq : q < i) : (D q (A ^ i)).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero]
  simp [D, coeff_iterate_derivative, A, mul_pow, coeff_X_pow_mul', not_le_of_gt hq]

theorem D_zero_eq_factorial (i : ℕ) : (D i (A ^ i)).eval 0 = (i.factorial : ℝ) := by
  rw [← coeff_zero_eq_eval_zero]
  simp only [D, coeff_iterate_derivative, zero_add, Nat.descFactorial_self, A, mul_pow]
  rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
  simp

theorem A_pow_comp (i : ℕ) : (A ^ i).comp (1 - X) = A ^ i := by
  rw [pow_comp]
  congr 1
  simp [A, mul_comp, sub_comp, mul_comm]

theorem D_one_reflect (i q : ℕ) :
    (D q (A ^ i)).eval 0 = (-1 : ℝ) ^ q * (D q (A ^ i)).eval 1 := by
  have he := congrArg (fun p : ℝ[X] => p.eval 0)
    (iterate_derivative_comp_one_sub_X (A ^ i) q)
  rw [A_pow_comp] at he
  simpa [D] using he

theorem D_one_factor (i q : ℕ) (hq : q < i) : (D q (A ^ i)).eval 1 = 0 := by
  have h := D_one_reflect i q
  rw [D_zero_factor i q hq] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (by norm_num))

def scale (i : ℕ) : ℝ := (-1 : ℝ) ^ i / (i.factorial : ℝ)

def shifted (i : ℕ) : ℝ[X] := C (scale i) * rod i

theorem shifted_zero (i : ℕ) : (shifted i).eval 0 = (-1 : ℝ) ^ i := by
  simp only [shifted, eval_mul, eval_C, rod, D_zero_eq_factorial, scale]
  field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i) :
    (i.factorial : ℝ) ≠ 0)]

theorem shifted_one (i : ℕ) : (shifted i).eval 1 = 1 := by
  simp only [shifted, eval_mul, eval_C, rod, scale]
  have h := D_one_reflect i i
  rw [D_zero_eq_factorial] at h
  rw [div_mul_eq_mul_div, ← h]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))

theorem shifted_ode (i : ℕ) :
    A * derivative (derivative (shifted i)) + B * derivative (shifted i) +
      C ((i:ℝ)*((i:ℝ)+1)) * shifted i = 0 := by
  simp only [shifted, derivative_C_mul]
  linear_combination C (scale i) * rod_ode i

theorem shifted_abs_le_one (i : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(shifted i).eval x| ≤ 1 := by
  by_cases hi : i = 0
  · subst i
    simp [shifted, rod, scale, D]
  apply shiftedEnergy_abs_le_one (a := (i : ℝ) * ((i : ℝ)+1)) (f := (shifted i).eval)
      (g := (shifted i).derivative.eval) (h := (shifted i).derivative.derivative.eval)
  · have : 0 < (i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)
    positivity
  · exact (shifted i).hasDerivAt
  · exact (shifted i).derivative.hasDerivAt
  · intro t
    have he := congrArg (fun p : ℝ[X] => p.eval t) (shifted_ode i)
    simpa [A, B] using he
  · rw [shifted_zero, ← pow_mul, Nat.mul_comm i, pow_mul]
    norm_num
  · rw [shifted_one, one_pow]
  · exact hx

end Leaderboard
#print axioms Leaderboard.shifted_abs_le_one
