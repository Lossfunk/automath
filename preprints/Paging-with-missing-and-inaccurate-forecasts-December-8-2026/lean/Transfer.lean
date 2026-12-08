import ExactPhase

open Finset
noncomputable section
namespace MixedPaging
open AutoMath.PassivePaging

lemma log_mul_pow_two (v : ℕ) (hv : 0<v) (j : ℕ) :
    Nat.log 2 (v*2^j) = Nat.log 2 v+j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,←mul_assoc,Nat.log_mul_base (by decide) (by positivity),ih]
    omega

lemma le_power (j : ℕ) : j+2 ≤ 2^(j+1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    change j+1+2≤2^(j+1+1)
    rw [pow_succ]
    omega

/-- Error loss stays additive after applying the dyadic potential. The
takeaway is deterministic: no independence is invoked on the error count. -/
theorem cutoff_linear_charge (b c d e z W : ℕ) (hc : 0<c)
    (hb : b ≤ c+1+d*(c+e+z)+2*W) :
    (c:ℝ)*weight c b ≤ (c:ℝ)*(Nat.log 2 (2+d+2*W)+1) + (e:ℝ)+z := by
  let v := 2+d+2*W
  let j := (e+z)/c
  have hm := Nat.mod_lt (e+z) hc
  have hdecomp := Nat.mod_add_div (e+z) c
  have hsz : e+z<c*(j+1) := by
    dsimp [j]
    nlinarith only [hm,hdecomp]
  have hd := Nat.mul_le_mul_left d hsz.le
  have hc1 : 1≤c := by omega
  have hW : 2*W ≤ c*(2*W) := by simpa using Nat.mul_le_mul_right (2*W) hc1
  have hf : c+1+2*W ≤ c*(2+2*W) := by nlinarith only [hW,hc1]
  have hff : c*(2+2*W) ≤ c*((2+2*W)*(j+2)) := by
    apply Nat.mul_le_mul_left
    simp
  have hbound : b ≤ c*(v*(j+2)) := by
    dsimp [v]
    nlinarith only [hb,hd,hf,hff]
  have hdiv : b/c≤v*(j+2) := by
    apply (Nat.div_le_iff_le_mul_add_pred hc).2
    omega
  have hl := Nat.log_monotone (b:=2) (hdiv.trans (Nat.mul_le_mul_left v (le_power j)))
  rw [log_mul_pow_two v (by dsimp [v]; omega)] at hl
  have hj : c*j ≤ e+z := by dsimp [j]; exact Nat.mul_div_le _ _
  have signs : 0≤(c:ℝ) := by positivity
  have hh : weight c b ≤ (Nat.log 2 v:ℝ)+(j:ℝ)+1 := by unfold weight; exact_mod_cast hl
  have hj' : (c:ℝ)*(j:ℝ) ≤ (e:ℝ)+z := by exact_mod_cast hj
  have hm' := mul_le_mul_of_nonneg_left hh signs
  change _ ≤ (c:ℝ)*(Nat.log 2 v+1)+(e:ℝ)+z
  linarith

#print axioms cutoff_linear_charge
end MixedPaging
