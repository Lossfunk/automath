import SigmaComparison
import Mathlib.Analysis.Normed.Group.Tannery

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FlintHills

theorem rationalPoleTerm_measurable (s : ℝ) {t : ℝ} (ht : 0<t) (r : ℚ) :
    Measurable (rationalPoleTerm s t r 0) := by
  have h : Continuous (fun x : ℝ => |x-(r:ℝ)| ^ t) := by
    apply Continuous.rpow_const ?_ (fun _ => Or.inr ht.le)
    fun_prop
  have e : rationalPoleTerm s t r 0 = fun x => (r.den:ℝ)^(-(s+t)) * (|x-(r:ℝ)|^t)⁻¹ := by
    ext x
    rw [rationalPoleTerm, sub_zero,max_eq_right (inv_nonneg.mpr (abs_nonneg _)), Real.inv_rpow (abs_nonneg _)]
  rw [e]
  exact measurable_const.mul h.measurable.inv

theorem rationalPoleTerm_tail_le (s : ℝ) {t : ℝ} (ht : 0<t) (r : ℚ) {u : ℝ} (hu : 0<u) :
    sineIntervalMeasure {x | u < rationalPoleTerm s t r 0 x} ≤
      ENNReal.ofReal (2 * (r.den:ℝ)^(-(1+s/t))) * ENNReal.ofReal (u^(-(1/t))) := by
  let a := (r.den:ℝ)^(-(s+t))
  let ν := (a/u)^(1/t)
  have hd : (0:ℝ)<r.den := by exact_mod_cast r.den_pos
  have ha : 0<a := Real.rpow_pos_of_pos hd _
  have hν : 0<ν := Real.rpow_pos_of_pos (div_pos ha hu) _
  have hsub : {x | u < rationalPoleTerm s t r 0 x} ⊆ Ioo ((r:ℝ)-ν) ((r:ℝ)+ν) := by
    intro x hx
    let y := |x-(r:ℝ)|
    change u < rationalPoleTerm s t r 0 x at hx
    rw [rationalPoleTerm, sub_zero,max_eq_right (inv_nonneg.mpr (abs_nonneg _)),
      Real.inv_rpow (abs_nonneg _)] at hx
    change u < a * (y^t)⁻¹ at hx
    have hy : 0<y := by
      by_contra! h
      have hy0 : y=0 := le_antisymm h (abs_nonneg _)
      rw [hy0,Real.zero_rpow ht.ne',inv_zero,mul_zero] at hx
      linarith
    rw [← div_eq_mul_inv, lt_div_iff₀ (Real.rpow_pos_of_pos hy _),mul_comm u] at hx
    have hy' := (lt_div_iff₀ hu).2 hx
    have hpow : ν^t = a/u := by
      dsimp [ν]
      rw [← Real.rpow_mul (div_nonneg ha.le hu.le), one_div_mul_cancel ht.ne',Real.rpow_one]
    have h := abs_lt.mp ((Real.rpow_lt_rpow_iff hy.le hν.le ht).mp (hpow ▸ hy'))
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hν' : ν = (r.den:ℝ)^(-(1+s/t))*u^(-(1/t)) := by
    dsimp [ν,a]
    rw [Real.div_rpow (Real.rpow_nonneg hd.le _) hu.le, ← Real.rpow_mul hd.le,
      show (-(s+t))*(1/t)= -(1+s/t) by field_simp; ring,
      Real.rpow_neg hu.le,div_eq_mul_inv]
  unfold sineIntervalMeasure
  rw [Measure.restrict_apply' measurableSet_Icc]
  calc
    _ ≤ volume (Ioo ((r:ℝ)-ν) ((r:ℝ)+ν)) := measure_mono (fun _ hx => hsub hx.1)
    _ = ENNReal.ofReal (2*ν) := by rw [Real.volume_Ioo]; congr 1; ring
    _ = _ := by
      rw [hν', ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (r.den:ℝ)^(-(1+s/t)))]
      congr 1
      ring

noncomputable def proxyMassWeight (p : ℝ) (r : ℚ) : ℝ :=
  if r ∈ Icc (0:ℚ) 1 then 2 * (r.den:ℝ)^(-(1+p)) else 0

noncomputable def proxyMassReal (p : ℝ) (N : ℕ) : ℝ :=
  ∑' r : ℚ, if N < r.den then proxyMassWeight p r else 0

private theorem proxyMassWeight_nonneg (p : ℝ) (r : ℚ) : 0 ≤ proxyMassWeight p r := by
  unfold proxyMassWeight
  split <;> positivity

theorem proxyMassWeight_summable {p : ℝ} (hp : 1<p) : Summable (proxyMassWeight p) := by
  have hbd : ∑' r : ℚ, ENNReal.ofReal (proxyMassWeight p r) ≤ 2 * rationalDenominatorMass p := by
    unfold rationalDenominatorMass
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro r
    by_cases hr : r ∈ Icc (0:ℚ) 1
    · rw [proxyMassWeight, if_pos hr, if_pos hr]
      have htwo : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [htwo,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
      apply ENNReal.ofReal_le_ofReal
      have hSides : 1 ≤ poleSides (r:ℝ) := by unfold poleSides; split <;> norm_num
      have := mul_le_mul_of_nonneg_right hSides (Real.rpow_nonneg (Nat.cast_nonneg r.den) (-(1+p)))
      linarith
    · simp only [proxyMassWeight,if_neg hr,ENNReal.ofReal_zero,mul_zero,le_rfl]
  have hfin : rationalDenominatorMass p ≠ ⊤ := by
    rw [rationalDenominatorMass_eq_twice_openRight,openRightDenominatorMass_eq_totient,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (totientPoleSeries_summable hp)]
    exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have htop := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hfin) hbd
  let C (r : ℚ) : ℝ≥0 := ⟨proxyMassWeight p r, proxyMassWeight_nonneg p r⟩
  apply (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := C)).mp
  have hEq : (fun r : ℚ => ENNReal.ofReal (proxyMassWeight p r)) = fun r => ((C r):ℝ≥0∞) := by
    funext r
    change ENNReal.ofReal ((C r):ℝ) = _
    exact ENNReal.ofReal_coe_nnreal
  rwa [hEq] at htop

theorem proxyMassReal_tendsto_zero {p : ℝ} (hp : 1<p) :
    Tendsto (proxyMassReal p) atTop (𝓝 0) := by
  unfold proxyMassReal
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (proxyMassWeight_summable hp)
    (f := fun N : ℕ => fun r : ℚ => if N < r.den then proxyMassWeight p r else 0)
    (g := fun _ => (0:ℝ))
  have h₁ (r : ℚ) : Tendsto (fun N : ℕ => if N < r.den then proxyMassWeight p r else 0)
      atTop (𝓝 0) := by
    apply (tendsto_const_nhds (x := (0:ℝ))).congr'
    filter_upwards [eventually_ge_atTop r.den] with N hN
    simp [not_lt_of_ge hN]
  have h₂ : ∀ᶠ N : ℕ in atTop, ∀ r : ℚ,
      ‖if N < r.den then proxyMassWeight p r else 0‖ ≤ proxyMassWeight p r := by
    apply Filter.Eventually.of_forall
    intro N r
    split
    · rw [Real.norm_eq_abs, abs_of_nonneg (proxyMassWeight_nonneg p r)]
    · rw [norm_zero]
      exact proxyMassWeight_nonneg p r
  simpa only [tsum_zero] using h h₁ h₂

noncomputable def proxyRestTerm (s t : ℝ) (N : ℕ) (r : ℚ) (x : ℝ) : ℝ :=
  if r ∈ Icc (0:ℚ) 1 ∧ N < r.den then rationalPoleTerm s t r 0 x else 0

noncomputable def proxyRest (s t : ℝ) (N : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ∑' r : ℚ, ENNReal.ofReal (proxyRestTerm s t N r x)

theorem proxy_rest_tail_le {s t : ℝ} (ht : 1<t) (hst : t<s) (N : ℕ) {u : ℝ} (hu : 0<u) :
    sineIntervalMeasure {x | ENNReal.ofReal u < proxyRest s t N x} ≤
      ENNReal.ofReal (1/(1-1/t)) * ENNReal.ofReal (proxyMassReal (s/t) N) *
        ENNReal.ofReal (u^(-(1/t))) := by
  have ht0 := zero_lt_one.trans ht
  have hp : (1:ℝ)/t<1 := (div_lt_iff₀ ht0).2 (by simpa using ht)
  have hst' : 1<s/t := (lt_div_iff₀ ht0).2 (by simpa using hst)
  let c (r : ℚ) : ℝ := if N < r.den then proxyMassWeight (s/t) r else 0
  have hc (r : ℚ) : 0≤c r := by dsimp [c]; split; exact proxyMassWeight_nonneg _ _; exact le_rfl
  have hs : Summable c := Summable.of_nonneg_of_le hc
    (fun r => by dsimp [c]; split; exact le_rfl; exact proxyMassWeight_nonneg _ _)
    (proxyMassWeight_summable hst')
  rw [show proxyMassReal (s/t) N = ∑' r, c r from rfl,
    ENNReal.ofReal_tsum_of_nonneg hc hs]
  apply sum_tail_le_at _ (proxyRestTerm s t N) _ _ (1/t) hp (fun r => ENNReal.ofReal (c r)) _ u hu
  · intro r
    change Measurable (fun x => proxyRestTerm s t N r x)
    by_cases hr : r ∈ Icc (0:ℚ) 1 ∧ N < r.den
    · simpa only [proxyRestTerm,if_pos hr] using rationalPoleTerm_measurable s ht0 r
    · simpa only [proxyRestTerm,if_neg hr] using (measurable_const (a := (0:ℝ)))
  · intro r x
    unfold proxyRestTerm
    split
    · exact rationalPoleTerm_nonneg _ _ _ _ _
    · exact le_rfl
  · intro r v hv
    by_cases hr : r ∈ Icc (0:ℚ) 1 ∧ N < r.den
    · simpa only [proxyRestTerm,if_pos hr,c,if_pos hr.2,proxyMassWeight,if_pos hr.1] using
        rationalPoleTerm_tail_le s ht0 r hv
    · simp only [proxyRestTerm,if_neg hr,not_lt_of_ge hv.le,Set.setOf_false,measure_empty,zero_le]

#print axioms proxy_rest_tail_le
#print axioms proxyMassReal_tendsto_zero
end FlintHills
