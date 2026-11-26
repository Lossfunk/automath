import SigmaInterpretation
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace FlintHills

noncomputable def densityMeasure (g : ℝ → ℝ) : Measure ℝ :=
  sineIntervalMeasure.withDensity (fun x => ENNReal.ofReal (g x))

theorem unitMeasure_univ : sineIntervalMeasure Set.univ = 1 := by
  simp [sineIntervalMeasure, Real.volume_Icc]

instance : IsFiniteMeasure sineIntervalMeasure :=
  ⟨unitMeasure_univ ▸ ENNReal.one_lt_top⟩

theorem densityMeasure_mono_const {g : ℝ → ℝ} {B : ℝ}
    (hB : ∀ x ∈ Icc (0:ℝ) 1, g x ≤ B) :
    densityMeasure g ≤ ENNReal.ofReal B • sineIntervalMeasure := by
  have h : ∀ᵐ x ∂sineIntervalMeasure, x ∈ Icc (0:ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  rw [densityMeasure, ← withDensity_const]
  apply withDensity_mono
  filter_upwards [h] with x hx
  exact ENNReal.ofReal_le_ofReal (hB x hx)

theorem densityMeasure_ne_top {g : ℝ → ℝ} {B : ℝ}
    (hB : ∀ x ∈ Icc (0:ℝ) 1, g x ≤ B) (A : Set ℝ) :
    densityMeasure g A ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (densityMeasure_mono_const hB A)
  change ENNReal.ofReal B * sineIntervalMeasure A ≠ ⊤
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

theorem densityMeasure_countable_null (g : ℝ → ℝ) {A : Set ℝ}
    (hA : A.Countable) : densityMeasure g A = 0 := by
  apply withDensity_absolutelyContinuous _ _
  unfold sineIntervalMeasure
  exact hA.measure_zero _

theorem densityMeasure_Icc_inter (g : ℝ → ℝ) (A : Set ℝ) :
    densityMeasure g (Icc 0 1 ∩ A) = densityMeasure g A := by
  have hnull : densityMeasure g (Icc (0:ℝ) 1)ᶜ = 0 := by
    apply withDensity_absolutelyContinuous _ _
    simp [sineIntervalMeasure, Measure.restrict_apply' measurableSet_Icc]
  have heq : Icc 0 1 ∩ A = A \ (Icc (0:ℝ) 1)ᶜ := by
    simp [diff_eq,inter_comm]
  rw [heq,measure_diff_null hnull]

theorem densityMeasure_volume_bounds (g : ℝ → ℝ) {A : Set ℝ} (hA : MeasurableSet A)
    (hAI : A ⊆ Icc (0:ℝ) 1) (l B : ℝ)
    (hl : ∀ x ∈ A, l≤g x) (hB : ∀ x ∈ A,g x≤B) :
    ENNReal.ofReal l * volume A ≤ densityMeasure g A ∧
      densityMeasure g A ≤ ENNReal.ofReal B * volume A := by
  rw [densityMeasure,withDensity_apply _ hA]
  have h0 : sineIntervalMeasure.restrict A = volume.restrict A := by
    rw [sineIntervalMeasure,Measure.restrict_restrict hA,inter_eq_left.mpr hAI]
  rw [h0]
  have hL : ∫⁻ x in A, ENNReal.ofReal l ∂volume ≤
      ∫⁻ x in A, ENNReal.ofReal (g x) ∂volume := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hA] with x hx
    exact ENNReal.ofReal_le_ofReal (hl x hx)
  have hU : ∫⁻ x in A, ENNReal.ofReal (g x) ∂volume ≤
      ∫⁻ x in A, ENNReal.ofReal B ∂volume := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hA] with x hx
    exact ENNReal.ofReal_le_ofReal (hB x hx)
  simpa only [lintegral_const,Measure.restrict_apply_univ] using And.intro hL hU

theorem density_pole_ball_tendsto (g : ℝ → ℝ) {a δ c B : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1) (hleft : a = 0 ∨ δ ≤ a)
    (hright : a = 1 ∨ δ ≤ 1 - a) (hc : 0 ≤ c)
    (hg : ContinuousAt g a) (hga : 0≤g a) (hB : ∀ x ∈ Icc (0:ℝ) 1, g x≤B) :
    Tendsto (fun u : ℝ => u*(densityMeasure g (poleInterval a (c/u))).toReal)
      atTop (𝓝 (poleSides a * c * g a)) := by
  have h₁ : ∀ ε>0, ∀ᶠ u : ℝ in atTop,
      poleSides a*c*max (g a-ε) 0 ≤ u*(densityMeasure g (poleInterval a (c/u))).toReal ∧
      u*(densityMeasure g (poleInterval a (c/u))).toReal ≤ poleSides a*c*(g a+ε) := by
    intro ε he
    obtain ⟨r,hr,hclose⟩ := Metric.mem_nhds_iff.mp
      (hg.tendsto (Metric.ball_mem_nhds (g a) he))
    filter_upwards [normalized_pole_ball_eventually ha hδ0 hδ hleft hright hc,
      eventually_gt_atTop (max (0:ℝ) (c/r))] with u hvol hu
    have hu0 : 0<u := (le_max_left _ _).trans_lt hu
    have hr' : c/u<r := by
      apply (div_lt_iff₀ hu0).mpr
      have := (div_lt_iff₀ hr).mp ((le_max_right _ _).trans_lt hu)
      linarith [mul_comm u r]
    let A := poleInterval a (c/u)
    have hclose' (x : ℝ) (hx : x∈A) : |g x-g a|<ε := by
      have hh : |x-a| < c/u := abs_lt.mpr ⟨by linarith [hx.2.1],by linarith [hx.2.2]⟩
      exact Real.dist_eq _ _ ▸ Metric.mem_ball.mp (hclose (Metric.mem_ball.mpr
        (by rw [Real.dist_eq]; exact hh.trans hr')))
    have h := densityMeasure_volume_bounds g (A := A) (measurableSet_Icc.inter measurableSet_Ioo)
      inter_subset_left (g a-ε) (g a+ε)
      (fun x hx => by have := (abs_lt.mp (hclose' x hx)).1; linarith)
      (fun x hx => by have := (abs_lt.mp (hclose' x hx)).2; linarith)
    have hA : volume A ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono (μ := volume) inter_subset_left)
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have hL := ENNReal.toReal_mono (densityMeasure_ne_top hB A) h.1
    have hU := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA) h.2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal'] at hL
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (add_nonneg hga he.le)] at hU
    change u * (volume A).toReal = poleSides a*c at hvol
    change _ ≤ u*(densityMeasure g A).toReal ∧ u*(densityMeasure g A).toReal ≤ _
    constructor
    · have hh := mul_le_mul_of_nonneg_left hL hu0.le
      rw [show u*(max (g a-ε) 0*(volume A).toReal) =
        (u*(volume A).toReal)*max (g a-ε) 0 by ring,hvol] at hh
      exact hh
    · have hh := mul_le_mul_of_nonneg_left hU hu0.le
      rw [show u*((g a+ε)*(volume A).toReal) =
        (u*(volume A).toReal)*(g a+ε) by ring,hvol] at hh
      exact hh
  have hL : Continuous (fun ε : ℝ => poleSides a*c*max (g a-ε) 0) := by fun_prop
  have hU : Continuous (fun ε : ℝ => poleSides a*c*(g a+ε)) := by fun_prop
  have hl := hL.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))
  have hu := hU.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))
  simp only [sub_zero,max_eq_left hga] at hl
  simp only [add_zero] at hu
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0<ε := self_mem_nhdsWithin
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨ε,he,hb'⟩ := (hpos.and ((tendsto_order.mp hl).1 b hb)).exists
    filter_upwards [h₁ ε he] with u h
    exact hb'.trans_le h.1
  · intro b hb
    obtain ⟨ε,he,hb'⟩ := (hpos.and ((tendsto_order.mp hu).2 b hb)).exists
    filter_upwards [h₁ ε he] with u h
    exact h.2.trans_lt hb'

#print axioms density_pole_ball_tendsto
end FlintHills
