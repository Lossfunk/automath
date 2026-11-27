import PhaseProbability
import WeakInterpolation
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal
namespace FlintHills

noncomputable def phaseAltRestConstant (s t q : ℝ) (N : ℕ) : ℝ :=
  ((1/(1-(1/t)*q)) * (∑' k : ℕ, (3*(((k+N+1:ℕ):ℝ)^(-s/t)))^q))^(1/q)

theorem choose_phase_exponent {s t : ℝ} (ht : 0<t) (hs : 1<s) (hst : t<s) :
    ∃ q : ℝ, 0<q ∧ q≤1 ∧ (1/t)*q<1 ∧ 1<(s/t)*q := by
  have hmin0 : 0<min 1 t := lt_min zero_lt_one ht
  have hs0 := zero_lt_one.trans hs
  have h₁ : t/s<1 := (div_lt_one hs0).mpr hst
  have h₂ : t/s<t := (div_lt_iff₀ hs0).mpr (by nlinarith [mul_pos ht (sub_pos.mpr hs)])
  have hm : t/s<min 1 t := lt_min h₁ h₂
  let q := (t/s+min 1 t)/2
  have hq1 : q<min 1 t := by unfold q; linarith only [hm]
  have hq2 : t/s<q := by unfold q; linarith only [hm]
  have hq0 : 0<q := by exact (div_pos ht hs0).trans hq2
  refine ⟨q,hq0,(hq1.trans_le (min_le_left _ _)).le,?_,?_⟩
  · rw [one_div,mul_comm,← div_eq_mul_inv]
    exact (div_lt_one ht).mpr (hq1.trans_le (min_le_right _ _))
  · have hmul := (div_lt_iff₀ hs0).mp hq2
    rw [div_mul_eq_mul_div,mul_comm s q]
    exact (lt_div_iff₀ ht).mpr (by simpa only [one_mul] using hmul)

theorem phaseAlt_summable {s t q : ℝ} (hq : 1<(s/t)*q) (N : ℕ) :
    Summable (fun k : ℕ => (3*(((k+N+1:ℕ):ℝ)^(-s/t)))^q) := by
  have h₀ : Summable (fun k : ℕ => 1/(k:ℝ)^((s/t)*q)) :=
    Real.summable_one_div_nat_rpow.mpr hq
  have h₁ := (summable_nat_add_iff (f := fun k : ℕ => 1/(k:ℝ)^((s/t)*q)) (N+1)).mpr h₀
  convert h₁.mul_left ((3:ℝ)^q) using 1
  ext k
  have hn : (0:ℝ)≤((k+N+1:ℕ):ℝ) := by positivity
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤3) (Real.rpow_nonneg hn _),← Real.rpow_mul hn,
    show -s/t*q= -((s/t)*q) by ring,Real.rpow_neg hn,one_div,Nat.add_assoc]

theorem phaseAltRest_zero {s t q : ℝ} (hq : 0<q) :
    Tendsto (phaseAltRestConstant s t q) atTop (𝓝 0) := by
  let f := fun k : ℕ => (3*(((k+1:ℕ):ℝ)^(-s/t)))^q
  have h := tendsto_sum_nat_add f
  have hl := h.const_mul (1/(1-(1/t)*q))
  have hl' : Tendsto
      (fun N : ℕ => (1/(1-(1/t)*q))*(∑' k : ℕ, (3*(((k+N+1:ℕ):ℝ)^(-s/t)))^q))
      atTop (𝓝 0) := by simpa only [f,mul_zero] using hl
  have hr := ((continuousAt_id.rpow_const (p:=1/q) (Or.inr (one_div_nonneg.mpr hq.le))).tendsto.comp hl')
  simpa only [Function.comp_def,id,Real.zero_rpow (one_div_ne_zero hq.ne')] using hr

theorem phaseAlt_scaled_remainder {β s t q : ℝ} (hb : β∈Icc (0:ℝ) 1) (ht : 0<t)
    (hq0 : 0<q) (hq1 : q≤1) (hαq : (1/t)*q<1) (hqs : 1<(s/t)*q)
    (N : ℕ) {u : ℝ} (hu : 0<u) :
    u^(1/t) * (sineIntervalMeasure {x | ENNReal.ofReal u < phaseRest β s t N x}).toReal
      ≤ phaseAltRestConstant s t q N := by
  have hm : sineIntervalMeasure univ≠⊤ := by
    rw [sineIntervalMeasure,Measure.restrict_apply_univ,Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  apply weak_tail_sum_interpolated sineIntervalMeasure hm
    (fun k x => phaseTerm β s t (k+N+1) x) (fun k => phaseTerm_measurable β s ht _)
    (fun k x => phaseTerm_nonneg β s t _ x) (one_div_pos.mpr ht) hq0 hq1 hαq
    (fun k => 3*(((k+N+1:ℕ):ℝ)^(-s/t))) (fun k => by positivity)
    (phaseAlt_summable hqs N) _ u hu
  intro k v hv
  rw [ENNReal.ofReal_mul (by positivity)]
  exact phaseTerm_tail_le hb s ht _ (Nat.succ_pos _) _ hv

#print axioms phaseAlt_scaled_remainder
end FlintHills
