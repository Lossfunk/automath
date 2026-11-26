import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BradleyTerryVarianceSchedule

open scoped BigOperators Matrix

noncomputable def weight (d : ℝ) : ℝ :=
  Real.exp (-|d|) / (1 + Real.exp (-|d|))^2

lemma weight_pos (d : ℝ) : 0 < weight d := by
  unfold weight
  positivity

lemma weight_le (d : ℝ) : weight d ≤ Real.exp (-|d|) := by
  unfold weight
  have h := Real.exp_pos (-|d|)
  apply div_le_self h.le
  nlinarith [sq_nonneg (Real.exp (-|d|))]

lemma exp_div_four_le_weight (d : ℝ) : Real.exp (-|d|) / 4 ≤ weight d := by
  unfold weight
  have h := Real.exp_pos (-|d|)
  have h1 : Real.exp (-|d|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg d))
  apply div_le_div_of_nonneg_left h.le (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) h.le]

noncomputable def info (a b c u v w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a*u + b*v, -(a*u); -(a*u), a*u + c*w]

noncomputable def detInfo (a b c u v w : ℝ) : ℝ := (info a b c u v w).det

lemma detInfo_eq (a b c u v w : ℝ) :
    detInfo a b c u v w = a*b*u*v + a*c*u*w + b*c*v*w := by
  simp [detInfo, info, Matrix.det_fin_two]
  ring

noncomputable def short (s : ℝ) : ℝ := 1/(s^2 + 2)
noncomputable def long (s : ℝ) : ℝ := (s^2+1)/(2*(s^2+2))

lemma schedule (s : ℝ) : 0 < short s ∧ 0 < long s ∧ short s + long s + long s = 1 := by
  have H : 0 < s^2+2 := by positivity
  refine ⟨by unfold short; positivity, by unfold long; positivity, ?_⟩
  unfold short long
  field_simp
  ring

lemma long_le_half (s : ℝ) : long s ≤ 1/2 := by
  unfold long
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma determinant_gap (R s a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hq : R * short s ≤ 1/8) (hw : R * b ≤ a/4) :
    R * detInfo a b c (short s) (long s) (long s) ≤
        detInfo a b c (1/2) (1/4) (1/4) := by
  have hL := long_le_half s
  have hL0 := (schedule s).2.1.le
  have hLs : long s * long s ≤ 1/4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL) hL0]
  have ht : (R * short s) * long s ≤ 1/16 := by
    calc
      _ ≤ (1/8) * long s := mul_le_mul_of_nonneg_right hq hL0
      _ ≤ 1/16 := by linarith
  have hA := mul_le_mul_of_nonneg_left ht (mul_nonneg ha hb)
  have hB := mul_le_mul_of_nonneg_left ht (mul_nonneg ha hc)
  have hC : (R*b)*c*(long s * long s) ≤ a*c/16 := by
    calc
      _ ≤ (a/4)*c*(long s * long s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw hc) (mul_nonneg hL0 hL0)
      _ ≤ a*c/16 := by
        have ht' := mul_le_mul_of_nonneg_left hLs (show 0 ≤ a/4*c by positivity)
        linarith
  have hD : 0 ≤ a*b/16 + b*c/16 := by positivity
  simp only [detInfo_eq]
  nlinarith only [hA, hB, hC, hD]

theorem arbitrary_gap_pointwise
    (R s x y z : ℝ) (hR : 1 ≤ R) (hs : 3+16*R ≤ s)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : s ≤ |z|) :
    R * detInfo (weight (x-y)) (weight (x-z)) (weight (y-z)) (short s) (long s) (long s) ≤
      detInfo (weight (x-y)) (weight (x-z)) (weight (y-z)) (1/2) (1/4) (1/4) := by
  apply determinant_gap R s _ _ _ (weight_pos _).le (weight_pos _).le (weight_pos _).le
  · unfold short
    have D : 0 < s^2+2 := by positivity
    rw [mul_one_div, div_le_iff₀ D]
    have F : 0 ≤ s*(s-1) := by
      apply mul_nonneg <;> linarith
    nlinarith
  · have X : |x-y| ≤ 2 := calc
      _ ≤ |x| + |y| := abs_sub x y
      _ ≤ _ := by linarith
    have Z : s - 1 ≤ |x-z| := by
      have h : |z| ≤ |z-x| + |x| := by simpa using abs_sub_le z x 0
      rw [abs_sub_comm z x] at h
      linarith
    have hA : Real.exp (-2) / 4 ≤ weight (x-y) := by
      calc
        _ ≤ Real.exp (-|x-y|) / 4 := by gcongr
        _ ≤ _ := exp_div_four_le_weight _
    have hB : weight (x-z) ≤ Real.exp (1-s) := by
      calc
        _ ≤ Real.exp (-|x-z|) := weight_le _
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    have hE : 16*R ≤ Real.exp (s-3) := by
      have := Real.add_one_le_exp (s-3)
      linarith
    have hE' := mul_le_mul_of_nonneg_right hE (Real.exp_pos (1-s)).le
    rw [← Real.exp_add] at hE'
    have hh : s - 3 + (1 - s) = -2 := by ring
    rw [hh] at hE'
    have hBB := mul_le_mul_of_nonneg_left hB (show 0 ≤ R by linarith)
    linarith

abbrev Signs := Bool × Bool × Bool

def sign (b : Bool) : ℝ := if b then 1 else -1

def scores (s : ℝ) (ω : Signs) : ℝ × ℝ × ℝ :=
  (sign ω.1, sign ω.2.1, s * sign ω.2.2)

noncomputable def mean (f : Signs → ℝ) : ℝ := (∑ ω : Signs, f ω) / 8

lemma sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]

lemma variance_schedule_is_pair_variance (s : ℝ) :
    let v₁ := fun ω => (scores s ω).1 - (scores s ω).2.1
    let v₂ := fun ω => (scores s ω).1 - (scores s ω).2.2
    let v₃ := fun ω => (scores s ω).2.1 - (scores s ω).2.2
    let var := fun f : Signs → ℝ => mean (fun ω => (f ω - mean f)^2)
    var v₁ = 2 ∧ var v₂ = s^2+1 ∧ var v₃ = s^2+1 := by
  simp only [mean, scores, Fintype.sum_prod_type, Fintype.sum_bool, sign, Bool.false_eq_true,
    Bool.true_eq, ↓reduceIte]
  constructor
  · ring
  · constructor <;> ring

noncomputable def criterion (s u v w : ℝ) : ℝ :=
  mean fun ω =>
    let t := scores s ω
    Real.log (detInfo (weight (t.1-t.2.1)) (weight (t.1-t.2.2)) (weight (t.2.1-t.2.2)) u v w)

theorem arbitrary_gap_finite_prior (R s : ℝ) (hR : 1 ≤ R) (hs : 3+16*R ≤ s) :
    Real.log R + criterion s (short s) (long s) (long s) ≤ criterion s (1/2) (1/4) (1/4) := by
  have hs0 : 0 ≤ s := by linarith
  have hR0 : 0 < R := by linarith
  unfold criterion mean
  rw [show Real.log R + (∑ x : Signs, _) / 8 =
      (∑ ω : Signs, (Real.log R +
        Real.log (detInfo (weight ((scores s ω).1-(scores s ω).2.1))
          (weight ((scores s ω).1-(scores s ω).2.2))
          (weight ((scores s ω).2.1-(scores s ω).2.2)) (short s) (long s) (long s)))) / 8 by
    rw [Finset.sum_add_distrib]
    norm_num
    ring]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro ω _
  let t := scores s ω
  have H := arbitrary_gap_pointwise R s t.1 t.2.1 t.2.2 hR hs
    (sign_abs ω.1).le (sign_abs ω.2.1).le (by
      change s ≤ |s * sign ω.2.2|
      rw [abs_mul, abs_of_nonneg hs0, sign_abs, mul_one])
  have D : 0 < detInfo (weight (t.1-t.2.1)) (weight (t.1-t.2.2)) (weight (t.2.1-t.2.2))
    (short s) (long s) (long s) := by
      rw [detInfo_eq]
      have := (schedule s).1
      have := (schedule s).2.1
      have := weight_pos (t.1-t.2.1)
      have := weight_pos (t.1-t.2.2)
      have := weight_pos (t.2.1-t.2.2)
      positivity
  exact (Real.log_mul hR0.ne' D.ne').symm ▸ Real.log_le_log (mul_pos hR0 D) H

noncomputable def winProb (d : ℝ) : ℝ := 1 / (1 + Real.exp (-d))

lemma weight_is_bernoulli_information (d : ℝ) :
    weight d = winProb d * (1 - winProb d) := by
  unfold weight winProb
  by_cases h : 0 ≤ d
  · rw [abs_of_nonneg h]
    field_simp
    ring
  · rw [abs_of_nonpos (le_of_not_ge h), neg_neg, Real.exp_neg]
    field_simp
    ring

lemma normalized_pair_variances (s : ℝ) :
    let a : ℝ := 2
    let b := s^2 + 1
    let c := s^2 + 1
    (a/(a+b+c), b/(a+b+c), c/(a+b+c)) = (short s, long s, long s) := by
  dsimp only
  unfold short long
  have E : (2 : ℝ) + (s^2+1) + (s^2+1) = 2*(s^2+2) := by ring
  rw [E]
  congr 1
  field_simp

#print axioms arbitrary_gap_pointwise
#print axioms arbitrary_gap_finite_prior
#print axioms variance_schedule_is_pair_variance


lemma universal_ratio_lower (s a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (1/4) * detInfo a b c (short s) (long s) (long s) ≤ detInfo a b c (1/2) (1/4) (1/4) := by
  have hq := (schedule s).2.2
  have h₁ := (schedule s).2.1.le
  have h₂ := long_le_half s
  have h₃ : short s ≤ 1 := by linarith
  have h₄ : short s * long s ≤ 1/2 := by calc
    _ ≤ 1 * long s := mul_le_mul_of_nonneg_right h₃ h₁
    _ ≤ _ := by simpa using h₂
  have h₅ : long s * long s ≤ 1/4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₂) h₁, h₂]
  have hA := mul_le_mul_of_nonneg_left h₄ (mul_nonneg ha hb)
  have hB := mul_le_mul_of_nonneg_left h₄ (mul_nonneg ha hc)
  have hC := mul_le_mul_of_nonneg_left h₅ (mul_nonneg hb hc)
  simp only [detInfo_eq]
  nlinarith only [hA, hB, hC]

noncomputable def logInfo (s₁ s₂ s₃ u v w : ℝ) : ℝ :=
  Real.log (detInfo (weight (s₁-s₂)) (weight (s₁-s₃)) (weight (s₂-s₃)) u v w)

lemma logInfo_baseline_pos (s x y z : ℝ) :
    0 < detInfo (weight (x-y)) (weight (x-z)) (weight (y-z)) (short s) (long s) (long s) := by
  rw [detInfo_eq]
  have := (schedule s).1
  have := (schedule s).2.1
  have := weight_pos (x-y)
  have := weight_pos (x-z)
  have := weight_pos (y-z)
  positivity

noncomputable def logGap (s x y z : ℝ) : ℝ :=
    logInfo x y z (1/2) (1/4) (1/4) - logInfo x y z (short s) (long s) (long s)

lemma logGap_universal (s x y z : ℝ) : Real.log (1/4) ≤ logGap s x y z := by
  have D := logInfo_baseline_pos s x y z
  have H := universal_ratio_lower s _ _ _ (weight_pos (x-y)).le (weight_pos (x-z)).le (weight_pos (y-z)).le
  have L := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 1/4) D) H
  rw [Real.log_mul (by norm_num) D.ne'] at L
  unfold logGap logInfo
  linarith

lemma logGap_on_event (R s x y z : ℝ) (hR : 1 ≤ R) (hs : 3+16*R ≤ s)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : s ≤ |z|) :
    Real.log R ≤ logGap s x y z := by
  have D := logInfo_baseline_pos s x y z
  have hR0 : 0 < R := by linarith
  have H := arbitrary_gap_pointwise R s x y z hR hs hx hy hz
  have L := Real.log_le_log (mul_pos hR0 D) H
  rw [Real.log_mul hR0.ne' D.ne'] at L
  unfold logGap logInfo
  linarith

open MeasureTheory

theorem logGap_expected_lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y Z : Ω → ℝ) (E : Set Ω) (hE : MeasurableSet E)
    (hEvents : ∀ ω ∈ E, |X ω| ≤ 1 ∧ |Y ω| ≤ 1 ∧ 1 ≤ |Z ω|)
    (R s : ℝ) (hR : 1 ≤ R) (hs : 3+16*R ≤ s)
    (hIntegrable : Integrable (fun ω => logGap s (X ω) (Y ω) (s*Z ω)) μ) :
    (μ E).toReal * (Real.log R - Real.log (1/4)) + Real.log (1/4) ≤
        ∫ ω, logGap s (X ω) (Y ω) (s*Z ω) ∂μ := by
  classical
  let d := Real.log R - Real.log (1/4)
  let f : Ω → ℝ := E.indicator (fun _ => d)
  have hInt : Integrable f μ := (integrable_const _).indicator hE
  have H := integral_mono (hInt.add (integrable_const (Real.log (1/4)))) hIntegrable
    (show (fun ω => f ω + Real.log (1/4)) ≤ _ from fun ω => by
      by_cases h : ω ∈ E
      · obtain ⟨hX, hY, hZ⟩ := hEvents ω h
        have hs0 : 0 ≤ s := by linarith
        have hAbs : s ≤ |s * Z ω| := by
          rw [abs_mul, abs_of_nonneg hs0]
          nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hZ)]
        simp only [f, Set.indicator_of_mem h, d, sub_add_cancel]
        exact logGap_on_event R s _ _ _ hR hs hX hY hAbs
      · simp only [f, Set.indicator_of_not_mem h, zero_add]
        exact logGap_universal s _ _ _)
  change (∫ ω, f ω + Real.log (1/4) ∂μ) ≤ _ at H
  rw [integral_add hInt (integrable_const _), integral_const] at H
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at H
  rw [show (∫ ω, f ω ∂μ) = (μ E).toReal * d by
    rw [show f = E.indicator (fun _ => d) by rfl, integral_indicator hE, integral_const]
    simp [Measure.real, hE, smul_eq_mul]] at H
  exact H

#print axioms logGap_expected_lower

end BradleyTerryVarianceSchedule
