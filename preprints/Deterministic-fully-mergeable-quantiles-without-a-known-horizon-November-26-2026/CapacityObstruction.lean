import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Filter Finset
open scoped BigOperators Topology
namespace CompatibleCompactor

/-- Eliminate the implicit logarithm in a storage bound. -/
lemma implicit_log_square (C : ℝ) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ x t : ℝ, 1 ≤ x → 1 ≤ t →
          x ≤ C*(t+Real.log x)^2 → x ≤ D*t^2 := by
  have cpos := Real.sqrt_pos.2 hC
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).def
       (show 0 < 1/(2*Real.sqrt C) by positivity)
  have hl : ∀ᶠ x : ℝ in atTop, Real.log x ≤ 1/(2*Real.sqrt C)*Real.sqrt x := by
    filter_upwards [h,eventually_ge_atTop (1:ℝ)] with x hx hx1
    rw [Real.norm_eq_abs,Real.norm_eq_abs,← Real.sqrt_eq_rpow,
      abs_of_nonneg (Real.log_nonneg hx1),abs_of_nonneg (Real.sqrt_nonneg _)] at hx
    exact hx
  obtain ⟨R,hR⟩ := eventually_atTop.mp hl
  refine ⟨max (4*C) (max 1 R), lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  intro x t hx ht h
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have ht2 : 1 ≤ t^2 := by nlinarith
  by_cases hlarge : R ≤ x
  · have hx0 : 0 ≤ x := zero_le_one.trans hx
    have hs : 0 ≤ t+Real.log x := add_nonneg ht0 (Real.log_nonneg hx)
    have hS : Real.sqrt x ≤ Real.sqrt C * (t+Real.log x) := by
      have h' := Real.sqrt_le_sqrt h
      rwa [Real.sqrt_mul hC.le,Real.sqrt_sq hs] at h'
    have hlog := mul_le_mul_of_nonneg_left (hR x hlarge) cpos.le
    have hid : Real.sqrt C * (1/(2*Real.sqrt C)*Real.sqrt x) = Real.sqrt x/2 := by
      field_simp [cpos.ne']
      ring
    rw [hid] at hlog
    rw [mul_add] at hS
    have hf : Real.sqrt x ≤ 2*Real.sqrt C*t := by linarith
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg x) hf 2
    rw [Real.sq_sqrt hx0, mul_pow, mul_pow, Real.sq_sqrt hC.le] at hsq
    norm_num at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · have hxD : x ≤ max (4*C) (max 1 R) :=
      (le_of_lt (lt_of_not_ge hlarge)).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact hxD.trans (by
      simpa using mul_le_mul_of_nonneg_left ht2
        (show 0 ≤ max (4*C) (max 1 R) from (by positivity : 0 ≤ 4*C).trans (le_max_left _ _)))

/-- On a window of a positive sequence, Cauchy–Schwarz forces an inverse
relation between total storage and total reciprocal capacity. -/
lemma window_cauchy (B : ℕ → ℝ) (hB : ∀ h, 0 < B h) (a : ℕ) :
    (a:ℝ)^2 ≤ (∑ h ∈ Ico a (2*a), B h) * (∑ h ∈ Ico a (2*a), 1 / B h) := by
  let W := Ico a (2*a)
  by_cases ha : a=0
  · simp [ha]
  have hm : a ∈ W := by
    simp only [W,mem_Ico]
    omega
  have hpos : 0 < ∑ h ∈ W, B h :=
    Finset.sum_pos' (fun i _ => (hB i).le) ⟨a,hm,hB a⟩
  have h := Finset.sq_sum_div_le_sum_sq_div W (fun _ => (1:ℝ))
    (fun i _ => hB i)
  have hcard : W.card = a := by
    dsimp [W]
    rw [Nat.card_Ico]
    omega
  rw [sum_const, nsmul_eq_mul, mul_one, hcard] at h
  simpa only [W,one_pow,mul_comm] using (div_le_iff₀ hpos).mp h

#print axioms implicit_log_square
#print axioms window_cauchy

/-- A bound on log² input size for the packed all-level witness implies
a uniform quadratic bound in height for its record count. -/
lemma packed_implies_quadratic
    (S mass : ℕ → ℝ) (hn : ∀ H, 1 ≤ H → 1 ≤ S H)
    (hmass0 : ∀ H, 1 ≤ H → 0 < mass H)
    (hmass : ∀ H, 1 ≤ H → mass H ≤ 2^(H:ℕ)*S H)
    (hbound : ∃ C > 0, ∀ H : ℕ, 1≤H → S H ≤ C*(1+Real.log (mass H))^2)
    (hunit : ∀ H, 1 ≤ H → 1 ≤ mass H) :
    ∃ D > 0, ∀ H : ℕ, 1≤H → S H ≤ D*(H:ℝ)^2 := by
  obtain ⟨C,hC,hcap⟩ := hbound
  obtain ⟨D,hD,hi⟩ := implicit_log_square C hC
  refine ⟨4*D,by positivity,?_⟩
  intro H hH
  have HR : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hlog := Real.log_le_log (hmass0 H hH) (hmass H hH)
  rw [Real.log_mul (by positivity) (by linarith [hn H hH]),Real.log_pow] at hlog
  have hl : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at this
    exact this
  have hp : 1 + Real.log (mass H) ≤ 2*(H:ℝ)+Real.log (S H) := by
    have hh := mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ H by positivity)
    linarith
  have h₁ : S H ≤ C*(2*(H:ℝ)+Real.log (S H))^2 :=
    (hcap H hH).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [Real.log_nonneg (hunit H hH)]) hp 2) hC.le)
  have h₂ := hi (S H) (2*(H:ℝ)) (hn H hH) (by linarith) h₁
  convert h₂ using 1 <;> ring

/-- Summable reciprocal capacity rules out a uniform quadratic capacity sum. -/
theorem reciprocal_excludes_quadratic
    (B : ℕ → ℝ) (hB : ∀ h, 0 < B h) (hS : Summable fun h => 1/B h) :
    ¬ ∃ C>0, ∀ H : ℕ, 1≤H → (∑ h ∈ range H, B h) ≤ C*(H:ℝ)^2 := by
  rintro ⟨C,hC,hcap⟩
  let f : ℕ → ℝ := fun h => 1/B h
  have hs : Tendsto (fun n => ∑ i ∈ range n, f i) atTop (𝓝 (∑' i, f i)) :=
    hS.hasSum.tendsto_sum_nat
  have hT : ∀ᶠ a : ℕ in atTop,
      |(∑ i ∈ range a, f i) - ∑' i, f i| < 1/(16*C) := by
    have h := Metric.tendsto_nhds.mp hs (1/(16*C)) (by positivity)
    simpa only [Real.dist_eq] using h
  obtain ⟨a,ha⟩ := eventually_atTop.mp hT
  let k := max a 1
  have hk : 0 < (k:ℝ) := by
    have : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    exact_mod_cast this
  have H1 := abs_lt.mp (ha k (le_max_left _ _))
  have H2 := abs_lt.mp (ha (2*k) (by dsimp [k]; omega))
  have hwin : (∑ h ∈ Ico k (2*k), 1/B h) < 1/(8*C) := by
    change (∑ h ∈ Ico k (2*k), f h) < _
    rw [sum_Ico_eq_sub _ (by omega : k ≤ 2*k)]
    have HH : 1/(16*C)+1/(16*C) = 1/(8*C) := by ring
    linarith [H1.1,H2.2]
  have hM : (∑ h ∈ Ico k (2*k), B h) ≤ 4*C*(k:ℝ)^2 := by
    have hsub := sum_le_sum_of_subset_of_nonneg
      (show Ico k (2*k) ⊆ range (2*k) from fun _ hi => mem_range.mpr (mem_Ico.mp hi).2)
      (f:=B) (fun h _ _ => (hB h).le)
    have hh := hsub.trans (hcap (2*k) (by dsimp [k]; omega))
    push_cast at hh
    convert hh using 1 <;> ring
  have hw := window_cauchy B hB k
  have hnn : 0 ≤ ∑ h ∈ Ico k (2*k), 1/B h := sum_nonneg (fun i _ => (div_pos zero_lt_one (hB i)).le)
  have hcauch := hw.trans (mul_le_mul_of_nonneg_right hM hnn)
  have hbad := hcauch.trans_lt (mul_lt_mul_of_pos_left hwin (by positivity : 0 < 4*C*(k:ℝ)^2))
  have he : 4*C*(k:ℝ)^2*(1/(8*C)) = (k:ℝ)^2/2 := by field_simp; ring
  rw [he] at hbad
  nlinarith

#print axioms packed_implies_quadratic
#print axioms reciprocal_excludes_quadratic
end CompatibleCompactor
