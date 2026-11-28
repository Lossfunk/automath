import RankWeights
import Mathlib.Tactic.LinearCombination

noncomputable section
open Polynomial
open scoped Polynomial
namespace Leaderboard

def A : ℝ[X] := X * (1 - X)
def B : ℝ[X] := 1 - C 2 * X

theorem derA : derivative A = B := by
  simp [A, B, derivative_mul, map_ofNat]
  ring

theorem derB : derivative B = C (-2) := by
  simp [B, derivative_mul]

def D (j : ℕ) (p : ℝ[X]) := (derivative^[j]) p

theorem Dsucc (j : ℕ) (p : ℝ[X]) :
    D (j+1) p = derivative (D j p) := by
  exact Function.iterate_succ_apply' derivative j p

theorem Dsucc_right (j : ℕ) (p : ℝ[X]) :
    D (j+1) p = D j (derivative p) := by rfl

theorem D_C (j : ℕ) (c : ℝ) (p : ℝ[X]) :
    D j (C c * p) = C c * D j p := iterate_derivative_C_mul c p j

theorem D_mul_B (j : ℕ) (p : ℝ[X]) :
    D (j+1) (B*p) = B * D (j+1) p - C (2 * ((j:ℝ)+1)) * D j p := by
  induction j with
  | zero =>
      simp [D, derivative_mul, derB, ← neg_mul, sub_eq_add_neg, map_ofNat]
      ring
  | succ j ih =>
      rw [Dsucc (j+1) (B*p), ih]
      simp only [derivative_sub, derivative_mul, derivative_C, derivative_one, derivative_ofNat,  derB, zero_mul, zero_add,
        ← Dsucc, Nat.cast_succ, map_add, map_mul, map_one, map_neg, map_ofNat]
      ring

theorem D_mul_A (j : ℕ) (p : ℝ[X]) :
    D (j+2) (A*p) = A * D (j+2) p + C ((j:ℝ)+2) * B * D (j+1) p -
      C (((j:ℝ)+1)*((j:ℝ)+2)) * D j p := by
  induction j with
  | zero =>
      simp [D, derivative_mul, derA, derB, ← neg_mul, sub_eq_add_neg, map_ofNat]
      ring
  | succ j ih =>
      have h : j + 1 + 2 = j + 2 + 1 := by omega
      rw [h, Dsucc (j+2) (A*p), ih]
      simp only [derivative_sub, derivative_add, derivative_mul, derivative_C, derivative_one, derivative_ofNat,  derA, derB,
        zero_mul, zero_add, ← Dsucc, Nat.cast_succ, map_add, map_mul, map_one, map_neg, map_ofNat]
      rw [← h]
      ring

theorem A_der_pow (i : ℕ) : A * derivative (A^i) = C (i:ℝ) * B * A^i := by
  cases i with
  | zero => simp
  | succ i =>
      rw [derivative_pow, derA]
      simp only [Nat.add_one_sub_one, ← C_eq_natCast, pow_succ]
      ring

/-- Unnormalized Rodrigues polynomial. The scaled ODE is independent of sign and normalization. -/
def rod (i : ℕ) : ℝ[X] := D i (A^i)

theorem rod_ode (i : ℕ) :
    A * derivative (derivative (rod i)) + B * derivative (rod i) +
      C ((i:ℝ)*((i:ℝ)+1)) * rod i = 0 := by
  cases i with
  | zero => simp [rod, D]
  | succ i =>
      have h := congrArg (D (i+2)) (A_der_pow (i+1))
      rw [D_mul_A, mul_assoc (C ((i + 1 : ℕ) : ℝ)) B (A ^ (i+1)), D_C, D_mul_B (i+1)] at h
      simp only [← Dsucc_right, Nat.cast_succ, map_add, map_mul, map_one, map_ofNat] at h
      simp only [rod, ← Dsucc, Nat.cast_succ, map_add, map_mul, map_one, map_ofNat]
      linear_combination h

end Leaderboard
#print axioms Leaderboard.rod_ode
