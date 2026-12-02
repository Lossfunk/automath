import MixedLower
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators
namespace ObliviousChores

theorem bernoulli_inverse (x : ℝ) (hx : 0≤x) (hx' : x≤1) (n : ℕ) :
    (1-x)^n * (1+(n:ℝ)*x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,mul_assoc]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr hx') _)
    nlinarith [mul_nonneg (show 0≤(n:ℝ)+1 by positivity) (sq_nonneg x)]

theorem binomial_half (N : ℕ) (hN : 0<N) :
    (((N:ℝ)-1)/(N:ℝ))^N ≤ (1:ℝ)/2 := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
  have H := bernoulli_inverse (1/(N:ℝ)) (by positivity)
    ((div_le_iff₀ hn).mpr (by simpa using hn1)) N
  have e : (1:ℝ)-1/(N:ℝ)=((N:ℝ)-1)/(N:ℝ) := by field_simp
  have e' : (N:ℝ)*(1/(N:ℝ))=1 := by field_simp
  rw [e,e',show (1:ℝ)+1=2 by norm_num] at H
  linarith

def blockCard (s : ℕ) : ℕ := (s*s)^s
def agentCount (s : ℕ) : ℕ := s*s*blockCard s

theorem hard_half {E : Type*} [Fintype E] {s : ℕ}
    (hs : 0<s) (α : ℝ) (hα : 0≤α) (h : 2*α<(s:ℝ))
    (weights : E → ℝ) (hw : ∀ e, 0≤weights e) (ht : ∑ e, weights e=1)
    (pol : E → Policy s) :
    ∃ a : Input (Draw s) (blockCard s), robustSuccess α weights pol a ≤ (1:ℝ)/2 := by
  obtain ⟨a,ha⟩ := hard_fixed_input hs α hα h (blockCard s) weights hw ht pol
  refine ⟨a,ha.trans ?_⟩
  rw [card_draw]
  exact binomial_half _ (pow_pos (Nat.mul_pos hs hs) _)

theorem agentCount_power (s : ℕ) : agentCount s=s^(2*s+2) := by
  unfold agentCount blockCard
  rw [pow_add,pow_mul,pow_two]
  ring

theorem log_rate (s : ℕ) (hs : 2≤s) :
    Real.log (agentCount s) / (6*Real.log (Real.log (agentCount s))) ≤ (s:ℝ)/2 := by
  have hsR : (2:ℝ)≤s := by exact_mod_cast hs
  have hpositive : (0:ℝ)<s := by linarith
  have l2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have x := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by positivity)
    rw [Real.log_inv] at x
    norm_num at x
    linarith
  have hlogs : (1:ℝ)/2 ≤ Real.log (s:ℝ) :=
    l2.trans (Real.strictMonoOn_log.monotoneOn (by norm_num) hpositive hsR)
  have eq : Real.log (agentCount s) = ((2:ℝ)*s+2)*Real.log (s:ℝ) := by
    rw [agentCount_power,Nat.cast_pow,Real.log_pow]
    push_cast
    rfl
  have hls : Real.log (s:ℝ)>0 := by linarith
  have hcmp : (s:ℝ)≤Real.log (agentCount s) := by
    rw [eq]
    nlinarith [mul_nonneg (by positivity : 0≤(s:ℝ)) (sub_nonneg.mpr hlogs)]
  have hcmp' : Real.log (s:ℝ)≤Real.log (Real.log (agentCount s)) :=
    Real.strictMonoOn_log.monotoneOn hpositive (hpositive.trans_le hcmp) hcmp
  have hll : 0<Real.log (Real.log (agentCount s)) := hls.trans_le hcmp'
  apply (div_le_iff₀ (by positivity : 0<6*Real.log (Real.log (agentCount s)))).mpr
  conv_lhs => rw [eq]
  have hh : (2:ℝ)*s+2 ≤ 3*s := by linarith
  have w := (mul_le_mul_of_nonneg_right hh hls.le).trans (mul_le_mul_of_nonneg_left hcmp' (by positivity : 0≤(3:ℝ)*s))
  convert w using 1 <;> ring

end ObliviousChores
#print axioms ObliviousChores.hard_half
#print axioms ObliviousChores.log_rate
