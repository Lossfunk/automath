import Density
import RodriguesEndpoints
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section
open Polynomial
open scoped Polynomial BigOperators Interval
namespace Leaderboard

theorem integrateAgainst_apply (q p : ℝ[X]) :
    integrateAgainst q p = ∫ x in (0 : ℝ)..1, p.eval x * q.eval x := rfl

theorem integrateAgainst_comm (p q : ℝ[X]) :
    integrateAgainst q p = integrateAgainst p q := by
  simp only [integrateAgainst_apply, mul_comm]

theorem integrateAgainst_C_mul (c : ℝ) (p q : ℝ[X]) :
    integrateAgainst (C c * q) p = c * integrateAgainst q p := by
  simp only [integrateAgainst_apply, eval_mul, eval_C, mul_left_comm (p.eval _) c,
    intervalIntegral.integral_const_mul]

theorem integrateAgainst_derivative (p q : ℝ[X]) (hq0 : q.eval 0 = 0) (hq1 : q.eval 1 = 0) :
    integrateAgainst (derivative q) p = -integrateAgainst q (derivative p) := by
  simp only [integrateAgainst_apply]
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      p.continuous.continuousOn q.continuous.continuousOn
      (fun x _ => p.hasDerivAt x) (fun x _ => q.hasDerivAt x)
      (p.derivative.continuous.intervalIntegrable 0 1) (q.derivative.continuous.intervalIntegrable 0 1),
    hq0, hq1]
  simp

theorem moment_move (i q : ℕ) (hq : q ≤ i) (p : ℝ[X]) :
    integrateAgainst (D q (A ^ i)) p =
      (-1 : ℝ)^q * integrateAgainst (A^i) (D q p) := by
  induction q generalizing p with
  | zero => simp [D]
  | succ q ih =>
      rw [Dsucc, integrateAgainst_derivative p _ (D_zero_factor i q (by omega))
        (D_one_factor i q (by omega)), ih (by omega), ← Dsucc_right]
      ring

theorem moment_shifted (i : ℕ) (p : ℝ[X]) :
    integrateAgainst (shifted i) p = integrateAgainst (A ^ i) (D i p) / (i.factorial : ℝ) := by
  rw [shifted, integrateAgainst_C_mul, rod, moment_move i i le_rfl, scale]
  have hfac : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hsign : (-1 : ℝ) ^ i * (-1 : ℝ)^i = 1 := by
    rw [← sq, ← pow_mul, Nat.mul_comm i, pow_mul]
    norm_num
  field_simp
  calc
    _ = ((-1 : ℝ)^i * (-1 : ℝ)^i) * integrateAgainst (A ^ i) (D i p) := by ring
    _ = _ := by rw [hsign, one_mul]

theorem integral_basis (n j : ℕ) (hj : j ≤ n) :
    uniformWeight (pattern n j) =
      1 / ((n : ℝ) + 1) / (n.choose j : ℝ) := by
  have hp : (n.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hj))
  have h := uniformWeight_rank n j hj
  rw [rankWeight_eq_choose_mul, patternWeight, mul_comm] at h
  exact (eq_div_iff hp).mpr h

theorem moment_above (i j : ℕ) (hij : j < i) :
    integrateAgainst (shifted i) (X ^ j) = 0 := by
  rw [moment_shifted, D, iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial_of_lt hij]
  simp

theorem moment_below (i j : ℕ) (hij : i ≤ j) :
    integrateAgainst (shifted i) (X ^ j) =
      (j.factorial : ℝ)^2 / (((j-i).factorial : ℝ) * ((j+i+1).factorial : ℝ)) := by
  rw [moment_shifted, D, iterate_derivative_X_pow_eq_C_mul, integrateAgainst_comm,
    integrateAgainst_C_mul, integrateAgainst_comm]
  have hpat : X^(j-i) * A^i = pattern (j+i) j := by
    rw [A, mul_pow, ← mul_assoc, ← pow_add]
    simp [pattern, Nat.sub_add_cancel hij]
  have harg : integrateAgainst (A ^ i) (X ^ (j - i)) = uniformWeight (pattern (j+i) j) := by
    rw [← hpat]
    simp [uniformWeight, integrateAgainst_apply]
  rw [harg, integral_basis (j+i) j (by omega)]
  have hf (n : ℕ) : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hc : ((j+i).choose j : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have hd : ((j-i).factorial : ℝ) * (j.descFactorial i : ℝ) = (j.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hij
  have hb : ((j+i).choose j : ℝ) * (j.factorial : ℝ) * (i.factorial : ℝ) =
      ((j+i).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n:=j+i) (k:=j) (by omega)
    have hidx : j + i - j = i := by omega
    rw [hidx] at h
    exact_mod_cast h
  have hs : ((j+i+1).factorial : ℝ) =
      (((j+i : ℕ):ℝ)+1) * ((j+i).factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hs, ← hb]
  field_simp [hc, hf, (by positivity : (((j+i : ℕ):ℝ)+1) ≠ 0)]
  simp only [Nat.cast_add] at *
  linear_combination
    (((j+i).choose j : ℝ) * (j.factorial : ℝ) * (i.factorial : ℝ) *
      ((j:ℝ)+(i:ℝ)+1)) * hd

end Leaderboard
#print axioms Leaderboard.moment_above
#print axioms Leaderboard.moment_below
