import FamiliesCore
import Exclusions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Real.Archimedean

open Polynomial
namespace MatrixSign.Optimality
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

local instance : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n:ℝ)) Nat.cast_injective

lemma eq_of_derivative_eval_zero {p q : RP} (h : p.derivative = q.derivative) (h0 : p.eval 0 = q.eval 0) :
    p = q := by
  have hd : (p-q).derivative = 0 := by rw [derivative_sub,h,sub_self]
  have he := eq_C_of_derivative_eq_zero hd
  have hh := congrArg (eval (0:ℝ)) he
  rw [eval_sub,h0,sub_self,eval_C] at hh
  rw [← hh,map_zero] at he
  exact sub_eq_zero.mp he


end
end MatrixSign.Optimality
