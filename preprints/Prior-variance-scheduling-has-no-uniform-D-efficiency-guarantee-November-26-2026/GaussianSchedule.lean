import BradleyTerryVarianceSchedule
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.MeasureTheory.Integral.Prod

namespace BradleyTerryVarianceSchedule
open MeasureTheory ProbabilityTheory
open scoped Real ENNReal

noncomputable def stdNormal : Measure ℝ := gaussianReal 0 1
instance : IsProbabilityMeasure stdNormal := by unfold stdNormal; infer_instance

abbrev GaussianSample := ℝ × ℝ × ℝ

noncomputable def normalPrior : Measure GaussianSample := stdNormal.prod (stdNormal.prod stdNormal)
instance : IsProbabilityMeasure normalPrior := by unfold normalPrior; infer_instance

def I : Set ℝ := Set.Icc (-1) 1
def J : Set ℝ := Set.Icc 1 2
def good : Set GaussianSample := I ×ˢ (I ×ˢ J)

lemma good_meas : MeasurableSet good := measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

lemma positive_stdNormal_interval (a b : ℝ) (h : a < b) : 0 < stdNormal (Set.Icc a b) := by
  rw [stdNormal, gaussianReal_apply _ one_ne_zero _]
  rw [pos_iff_ne_zero]
  intro hz
  have hh := (lintegral_eq_zero_iff' (measurable_gaussianPDF 0 1).aemeasurable).mp hz
  have hfalse : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), False := by
    filter_upwards [hh] with x hx
    exact (ne_of_gt (gaussianPDF_pos 0 one_ne_zero x)) hx
  have hzero : (volume.restrict (Set.Icc a b)) Set.univ = 0 := by
    rw [ae_iff] at hfalse
    simpa only [not_false_eq_true, Set.setOf_true] using hfalse
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc] at hzero
  exact (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr h))) hzero

lemma good_pos : 0 < (normalPrior good).toReal := by
  have hpI : 0 < stdNormal I := positive_stdNormal_interval _ _ (by norm_num)
  have hpJ : 0 < stdNormal J := positive_stdNormal_interval _ _ (by norm_num)
  apply ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  unfold normalPrior good
  rw [Measure.prod_prod, Measure.prod_prod]
  exact mul_ne_zero hpI.ne' (mul_ne_zero hpI.ne' hpJ.ne')

lemma good_bounds (p : GaussianSample) (h : p ∈ good) :
    |p.1| ≤ 1 ∧ |p.2.1| ≤ 1 ∧ 1 ≤ |p.2.2| := by
  change (-(1:ℝ) ≤ p.1 ∧ p.1 ≤ 1) ∧
    ((-(1:ℝ) ≤ p.2.1 ∧ p.2.1 ≤ 1) ∧ (1 ≤ p.2.2 ∧ p.2.2 ≤ 2)) at h
  exact ⟨abs_le.mpr h.1, abs_le.mpr h.2.1, h.2.2.1.trans (le_abs_self _)⟩


def linear (a b c : ℝ) (p : GaussianSample) : ℝ := a*p.1 + (b*p.2.1+c*p.2.2)

lemma stdNormal_mgf (t : ℝ) : mgf id stdNormal t = Real.exp (t^2/2) := by
  simpa using (mgf_gaussianReal (p := stdNormal) (X := id) (μ := 0) (v := 1) Measure.map_id t)

lemma linear_mgf (a b c t : ℝ) :
    mgf (linear a b c) normalPrior t = Real.exp ((a^2+b^2+c^2)*t^2/2) := by
  have h (p : GaussianSample) :
      Real.exp (t * linear a b c p) =
        Real.exp ((t*a)*p.1) * (Real.exp ((t*b)*p.2.1) * Real.exp ((t*c)*p.2.2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold linear
    ring
  simp only [mgf, h, normalPrior]
  rw [integral_prod_mul (fun x : ℝ => Real.exp ((t*a)*x))
    (fun y : ℝ × ℝ => Real.exp ((t*b)*y.1) * Real.exp ((t*c)*y.2)),
    integral_prod_mul (fun x : ℝ => Real.exp ((t*b)*x)) (fun y : ℝ => Real.exp ((t*c)*y))]
  change mgf id stdNormal (t*a) * (mgf id stdNormal (t*b) * mgf id stdNormal (t*c)) = _
  simp only [stdNormal_mgf]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

lemma linear_mem_interior (a b c t : ℝ) : t ∈ interior (integrableExpSet (linear a b c) normalPrior) := by
  have H : integrableExpSet (linear a b c) normalPrior = Set.univ := by
    ext v
    simp only [Set.mem_univ, iff_true]
    change Integrable (fun ω => Real.exp (v * linear a b c ω)) normalPrior
    by_contra hn
    have F := integral_undef hn
    change mgf (linear a b c) normalPrior v = 0 at F
    rw [linear_mgf] at F
    exact (Real.exp_pos _).ne' F
  rw [H, interior_univ]
  trivial

lemma linear_integrable (a b c : ℝ) : Integrable (linear a b c) normalPrior := by
  simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet (linear_mem_interior a b c 0) 1

noncomputable def vCenter (f : GaussianSample → ℝ) : ℝ :=
  ∫ ω, (f ω - ∫ q, f q ∂normalPrior)^2 ∂normalPrior

lemma linear_center_var (a b c : ℝ) :
    vCenter (linear a b c) = a^2+b^2+c^2 := by
  let k := a^2+b^2+c^2
  have hc : cgf (linear a b c) normalPrior = fun t => k*t^2/2 := by
    funext t
    rw [cgf, linear_mgf, Real.log_exp]
  have hd : deriv (cgf (linear a b c) normalPrior) = fun t => k*t := by
    rw [hc]
    funext t
    have hh := (((hasDerivAt_id t).pow 2).const_mul k).div_const 2
    convert hh.deriv using 1
    simp [id]
    ring
  have hz : deriv (cgf (linear a b c) normalPrior) 0 = 0 := by rw [hd]; simp
  have hm : (∫ q, linear a b c q ∂normalPrior) = 0 := by
    rw [← deriv_mgf_zero (linear_mem_interior a b c 0)]
    have hx : mgf (linear a b c) normalPrior = fun t => Real.exp (k*t^2/2) := by
      funext t
      exact linear_mgf a b c t
    rw [hx]
    have H := (Real.hasDerivAt_exp _).comp (0:ℝ) ((((hasDerivAt_id (0:ℝ)).pow 2).const_mul k).div_const 2)
    simpa using H.deriv
  have H := iteratedDeriv_two_cgf_eq_integral (linear_mem_interior a b c 0)
  rw [show iteratedDeriv 2 (cgf (linear a b c) normalPrior) = deriv (deriv (cgf (linear a b c) normalPrior)) by
    rw [iteratedDeriv_succ]; simp only [iteratedDeriv_one]] at H
  have hk : deriv (fun t : ℝ => k*t) 0 = k := by
    simpa [id] using ((hasDerivAt_id (0:ℝ)).const_mul k).deriv
  rw [hd, hk] at H
  rw [linear_mgf] at H
  simp at H
  unfold vCenter
  rw [hm]
  simpa [hz, k] using H.symm


lemma weight_cont : Continuous weight := by
  unfold weight
  exact (Real.continuous_exp.comp continuous_abs.neg).div
    ((continuous_const.add (Real.continuous_exp.comp continuous_abs.neg)).pow 2) (fun _ => by positivity)

lemma logInfo_abs_le (x y z u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hu' : u ≤ 1) (hv' : v ≤ 1) (hw' : w ≤ 1) :
    |logInfo x y z u v w| ≤ |Real.log (u*v/16)| + Real.log 3 + |x-y| + |x-z| := by
  let a := weight (x-y)
  let b := weight (x-z)
  let c := weight (y-z)
  have A : 0 < a := weight_pos _
  have B : 0 < b := weight_pos _
  have C : 0 < c := weight_pos _
  have hU (d : ℝ) : weight d ≤ 1 :=
    (weight_le d).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))
  have huprod : 0 < u*v/16 := by positivity
  have h₁ : (u*v/16) * Real.exp (-|x-y| - |x-z|) ≤ a*b*u*v := by
    rw [sub_eq_add_neg, Real.exp_add]
    have H := mul_le_mul (exp_div_four_le_weight (x-y)) (exp_div_four_le_weight (x-z))
      (by positivity) A.le
    have F := mul_le_mul_of_nonneg_right H (show 0 ≤ u*v by positivity)
    nlinarith only [F]
  have h₂ : a*b*u*v ≤ detInfo a b c u v w := by rw [detInfo_eq]; nlinarith [show 0 ≤ a*c*u*w by positivity, show 0 ≤ b*c*v*w by positivity]
  have h₃ : detInfo a b c u v w ≤ 3 := by
    have prod_le (p q r t : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (ht : 0 ≤ t)
        (hp' : p ≤ 1) (hq' : q ≤ 1) (hr' : r ≤ 1) (ht' : t ≤ 1) :
        p*q*r*t ≤ 1 := by
      have HB := mul_le_mul hp' hq' hq zero_le_one
      have HC := mul_le_mul HB hr' hr (by positivity)
      simpa using mul_le_mul HC ht' ht (by positivity)
    rw [detInfo_eq]
    linarith [prod_le a b u v A.le B.le hu.le hv.le (hU _) (hU _) hu' hv',
      prod_le a c u w A.le C.le hu.le hw.le (hU _) (hU _) hu' hw',
      prod_le b c v w B.le C.le hv.le hw.le (hU _) (hU _) hv' hw']
  have L := Real.log_le_log (mul_pos huprod (Real.exp_pos _)) (h₁.trans h₂)
  rw [Real.log_mul huprod.ne' (Real.exp_pos _).ne', Real.log_exp] at L
  have U := Real.log_le_log (lt_of_lt_of_le (by positivity) h₂) h₃
  change |Real.log (detInfo a b c u v w)| ≤ _
  have hLog : 0 ≤ Real.log (3:ℝ) := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor <;> linarith [abs_nonneg (x-y), abs_nonneg (x-z), abs_nonneg (Real.log (u*v/16)), neg_abs_le (Real.log (u*v/16))]

lemma logInfo_integrable (s u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hu' : u ≤ 1) (hv' : v ≤ 1) (hw' : w ≤ 1) :
    Integrable (fun p : GaussianSample => logInfo p.1 p.2.1 (s*p.2.2) u v w) normalPrior := by
  have h₁ : Integrable (fun p : GaussianSample => p.1 - p.2.1) normalPrior := by
    convert linear_integrable 1 (-1) 0 using 1
    funext p
    simp [linear]
    ring
  have h₂ : Integrable (fun p : GaussianSample => p.1 - s * p.2.2) normalPrior := by
    convert linear_integrable 1 0 (-s) using 1
    funext p
    simp [linear]
    ring
  have IM := (((integrable_const (|Real.log (u*v/16)| + Real.log 3)).add h₁.abs).add h₂.abs :
    Integrable (fun p : GaussianSample => |Real.log (u*v/16)| + Real.log 3 + |p.1-p.2.1| + |p.1-s*p.2.2|) normalPrior)
  apply IM.mono'
  · apply Measurable.aestronglyMeasurable
    unfold logInfo
    apply Measurable.log
    simp only [detInfo_eq]
    have hwc := weight_cont
    fun_prop
  · exact Filter.Eventually.of_forall (fun p => by
      rw [Real.norm_eq_abs]
      exact logInfo_abs_le _ _ _ _ _ _ hu hv hw hu' hv' hw')

noncomputable def gaussianCriterion (s u v w : ℝ) : ℝ :=
  ∫ p : GaussianSample, logInfo p.1 p.2.1 (s*p.2.2) u v w ∂normalPrior

lemma gaussian_contrast_variances (s : ℝ) :
    vCenter (fun p => p.1-p.2.1) = 2 ∧
    vCenter (fun p => p.1-s*p.2.2) = s^2+1 ∧
    vCenter (fun p => p.2.1-s*p.2.2) = s^2+1 := by
  constructor
  · convert linear_center_var 1 (-1) 0 using 1
    · congr 1
      funext p
      simp [linear]
      ring
    · norm_num
  · constructor
    · convert linear_center_var 1 0 (-s) using 1
      · congr 1
        funext p
        simp [linear]
        ring
      · ring
    · convert linear_center_var 0 1 (-s) using 1
      · congr 1
        funext p
        simp [linear]
        ring
      · ring

theorem gaussian_expected_gap_bound (R s : ℝ) (hR : 1 ≤ R) (hs : 3+16*R ≤ s) :
    (normalPrior good).toReal * (Real.log R - Real.log (1/4)) + Real.log (1/4) ≤
      gaussianCriterion s (1/2) (1/4) (1/4) - gaussianCriterion s (short s) (long s) (long s) := by
  have IP := logInfo_integrable s (1/2) (1/4) (1/4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := schedule s
  have IL := logInfo_integrable s (short s) (long s) (long s) h.1 h.2.1 h.2.1
    (by linarith only [h.2.1, h.2.2])
    ((long_le_half s).trans (by norm_num)) ((long_le_half s).trans (by norm_num))
  unfold gaussianCriterion
  rw [← integral_sub IP IL]
  exact logGap_expected_lower normalPrior Prod.fst (fun p => p.2.1) (fun p => p.2.2)
    good good_meas good_bounds R s hR hs (IP.sub IL)

theorem arbitrary_gap_gaussian (T : ℝ) :
    ∃ s : ℝ, 0 < s ∧ T ≤ gaussianCriterion s (1/2) (1/4) (1/4) -
      gaussianCriterion s (short s) (long s) (long s) := by
  let p := (normalPrior good).toReal
  let L := Real.log (1/4)
  have hp : 0 < p := good_pos
  let M := max 0 ((T-L)/p+L)
  let R := Real.exp M
  have hR : 1 ≤ R := Real.one_le_exp_iff.mpr (le_max_left _ _)
  refine ⟨3+16*R, by linarith, ?_⟩
  apply le_trans _ (gaussian_expected_gap_bound R _ hR le_rfl)
  change T ≤ p * (Real.log (Real.exp M) - L) + L
  rw [Real.log_exp]
  have H : (T-L)/p ≤ M-L := by
    unfold M
    linarith [le_max_right 0 ((T-L)/p+L)]
  have H' := (div_le_iff₀ hp).mp H
  linarith

noncomputable def gaussianVarianceSchedule (s : ℝ) : ℝ × ℝ × ℝ :=
  let a := vCenter fun p => p.1-p.2.1
  let b := vCenter fun p => p.1-s*p.2.2
  let c := vCenter fun p => p.2.1-s*p.2.2
  (a/(a+b+c), b/(a+b+c), c/(a+b+c))

lemma gaussianVarianceSchedule_eq (s : ℝ) :
    gaussianVarianceSchedule s = (short s, long s, long s) := by
  obtain ⟨A, B, C⟩ := gaussian_contrast_variances s
  unfold gaussianVarianceSchedule
  dsimp only
  rw [A, B, C]
  exact normalized_pair_variances s

theorem arbitrary_gap_actual_gaussian_variance_schedule (T : ℝ) :
    ∃ s : ℝ, 0 < s ∧ T ≤ gaussianCriterion s (1/2) (1/4) (1/4) -
      gaussianCriterion s (gaussianVarianceSchedule s).1 (gaussianVarianceSchedule s).2.1
        (gaussianVarianceSchedule s).2.2 := by
  simp only [gaussianVarianceSchedule_eq]
  exact arbitrary_gap_gaussian T

#print axioms arbitrary_gap_actual_gaussian_variance_schedule

#print axioms gaussian_contrast_variances
#print axioms logInfo_integrable
#print axioms arbitrary_gap_gaussian

end BradleyTerryVarianceSchedule
