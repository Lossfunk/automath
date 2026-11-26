import RobustD
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Matrix MeasureTheory
open scoped BigOperators Real Matrix

namespace RobustD
variable {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

noncomputable def logFraction (x : ℝ) : ℝ := Real.log (4 * w x)

lemma logFraction_nonpos (x : ℝ) : logFraction x ≤ 0 := by
  unfold logFraction
  apply (Real.log_nonpos_iff (by have := w_pos x; positivity)).mpr
  nlinarith [w_le x]

lemma logFraction_sq_le_fourth (x : ℝ) : (logFraction x)^2 ≤ x^4/16 := by
  have h0 := logFraction_nonpos x
  have h1 : -x^2/4 ≤ logFraction x := centered_log_w x
  have he := sq_le_sq' (a := logFraction x) (b := x^2/4) (by linarith)
    (h0.trans (by positivity))
  nlinarith

lemma exp_le_quadratic_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    Real.exp x ≤ 1 + x + x^2/2 := by
  let f : ℝ → ℝ := fun y => 1 + y + y^2/2 - Real.exp y
  have hd (y : ℝ) : HasDerivAt f (1+y-Real.exp y) y := by
    have h := (((hasDerivAt_const y (1:ℝ)).add (hasDerivAt_id y)).add
      (((hasDerivAt_id y).pow 2).div_const 2)).sub (Real.hasDerivAt_exp y)
    convert h using 1 <;> simp <;> ring
  have hm : Antitone f := antitone_of_deriv_nonpos
    (fun y => (hd y).differentiableAt)
    (fun y => by rw [(hd y).deriv]; linarith [Real.add_one_le_exp y])
  have hl := hm hx
  change 1 + 0 + (0:ℝ)^2/2 - Real.exp 0 ≤ 1 + x + x^2/2 - Real.exp x at hl
  simp only [Real.exp_zero] at hl
  linarith

lemma logFraction_measurable : Measurable logFraction :=
  Real.measurable_log.comp (measurable_const.mul continuous_w.measurable)

lemma integral_logFraction_integrable (D : Ω → ℝ) (hD : Measurable D)
    (h2 : Integrable (fun ω => (D ω)^2) μ) :
    Integrable (fun ω => logFraction (D ω)) μ := by
  have hQ : Integrable (fun ω => (D ω)^2 / 4) μ := by
    simpa only [div_eq_mul_inv] using h2.mul_const (4:ℝ)⁻¹
  refine hQ.mono' (logFraction_measurable.comp hD).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonpos (logFraction_nonpos _)]
  have h : -(D ω)^2/4 ≤ logFraction (D ω) := centered_log_w _
  linarith

lemma integral_logistic_weight_integrable (D : Ω → ℝ) (hD : Measurable D) :
    Integrable (fun ω => w (D ω)) μ := by
  apply (integrable_const (1/4:ℝ)).mono' (continuous_w.measurable.comp hD).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ω => by
    change ‖w (D ω)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_pos (w_pos _)]
    exact w_le _

noncomputable def geometric (D : Ω → ℝ) : ℝ :=
    Real.exp (∫ ω, logFraction (D ω) ∂μ) / 4

lemma geometric_pos (D : Ω → ℝ) : 0 < geometric μ D := by
  unfold geometric
  positivity

lemma exp_logFraction (x : ℝ) : Real.exp (logFraction x) = 4*w x :=
  Real.exp_log (mul_pos (by norm_num) (w_pos x))

lemma geometric_fourth_ratio (D : Ω → ℝ) (hD : Measurable D)
    (h2 : Integrable (fun ω => (D ω)^2) μ) (h4 : Integrable (fun ω => (D ω)^4) μ) :
    (∫ ω, w (D ω) ∂μ) / geometric μ D - 1 ≤
      Real.exp ((∫ ω, (D ω)^2 ∂μ) / 4) * (∫ ω, (D ω)^4 ∂μ) / 32 := by
  let m := ∫ ω, logFraction (D ω) ∂μ
  let q := ∫ ω, (D ω)^4 ∂μ
  have hl := integral_logFraction_integrable μ D hD h2
  have hw := integral_logistic_weight_integrable μ D hD
  have hqI : Integrable (fun ω => (D ω)^4 / 32) μ := by
    simpa only [div_eq_mul_inv] using h4.mul_const (32:ℝ)⁻¹
  have hz ω : 4*w (D ω) ≤ 1 + logFraction (D ω) + (D ω)^4/32 := by
    have he := exp_le_quadratic_of_nonpos (logFraction_nonpos (D ω))
    rw [exp_logFraction] at he
    linarith [logFraction_sq_le_fourth (D ω)]
  have hR : Integrable (fun ω => 1 + logFraction (D ω) + (D ω)^4/32) μ :=
    ((integrable_const (1:ℝ)).add hl).add hqI
  have hn := integral_mono (hw.const_mul 4) hR hz
  rw [integral_const_mul] at hn
  have hInt : (∫ ω, (1 : ℝ) + logFraction (D ω) + (D ω)^4/32 ∂μ) =
      1 + m + q / 32 := by
    rw [show (∫ ω, (1 : ℝ) + logFraction (D ω) + (D ω)^4/32 ∂μ) =
        (∫ ω, (1 : ℝ) + logFraction (D ω) ∂μ) + (∫ ω, (D ω)^4/32 ∂μ) from
      integral_add ((integrable_const (1:ℝ)).add hl) hqI,
      integral_add (integrable_const (1:ℝ)) hl, integral_const,
      measureReal_univ_eq_one, one_smul]
    simp only [m, q, div_eq_mul_inv, integral_mul_const]
  rw [hInt] at hn
  simp only [div_eq_mul_inv, integral_mul_const] at hn
  have hN : 4 * (∫ ω, w (D ω) ∂μ) - Real.exp m ≤ q / 32 := by
    dsimp [m,q] at *
    linarith [Real.add_one_le_exp (∫ ω, logFraction (D ω) ∂μ)]
  have h2I : Integrable (fun ω => -(D ω)^2/4) μ := by
    simpa only [div_eq_mul_inv, neg_mul, Pi.neg_apply] using h2.neg.mul_const (4:ℝ)⁻¹
  have hm := integral_mono h2I hl (fun ω => centered_log_w (D ω))
  simp only [div_eq_mul_inv, integral_mul_const, integral_neg] at hm
  have hlo : -((∫ ω, (D ω)^2 ∂μ) / 4) ≤ m := by
    dsimp [m]
    linarith
  have hbound : (Real.exp m)⁻¹ ≤ Real.exp ((∫ ω, (D ω)^2 ∂μ) / 4) := by
    rw [← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    linarith
  have he : 0 < Real.exp m := by positivity
  change (∫ ω, w (D ω) ∂μ) / (Real.exp m / 4) - 1 ≤ _
  calc
    _ = (4 * (∫ ω, w (D ω) ∂μ) - Real.exp m) * (Real.exp m)⁻¹ := by
      field_simp [he.ne']
      <;> ring
    _ ≤ (q/32) * (Real.exp m)⁻¹ := mul_le_mul_of_nonneg_right hN (by positivity)
    _ ≤ (q/32) * Real.exp ((∫ ω, (D ω)^2 ∂μ) / 4) := by
      have hp : 0 ≤ q := integral_nonneg (fun ω => by positivity)
      exact mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by dsimp [q]; ring
lemma reference_sandwich_of_ratio (A : E → Matrix I I ℝ) (p : E → ℝ)
    (D : E → Ω → ℝ) (R : E → ℝ) (K : ℝ)
    (hA : ∀ e, (A e).PosSemidef) (hp : ∀ e, 0 ≤ p e)
    (hn : (info A (fun e => p e / 4)).PosDef)
    (hD : ∀ e, Measurable (D e)) (h2 : ∀ e, Integrable (fun ω => (D e ω)^2) μ)
    (hR : ∀ e, 0 < R e)
    (hLR : ∀ e, Real.log (4 * R e) ≤ ∫ ω, logFraction (D e ω) ∂μ)
    (hK : ∀ e, (∫ ω, w (D e ω) ∂μ) / R e - 1 ≤ K) :
    (Real.log (info A (fun e => p e * R e)).det) ≤ expectedScore μ A p D ∧
    expectedScore μ A p D ≤ (Real.log (info A (fun e => p e * R e)).det) + (Fintype.card I : ℝ) * K := by
  let g e := p e * R e
  let Z e (ω : Ω) := logFraction (D e ω) - Real.log (4 * R e)
  have hG : (info A g).PosDef := by
    have h := info_posdef_rescale A (fun e => p e / 4) (fun e => 4 * R e) hA
      (fun e => div_nonneg (hp e) (by norm_num)) (fun e => mul_pos (by norm_num) (hR e)) hn
    convert h using 2
    · funext e
      ring
  obtain ⟨a,_,ha,hs,hl,hu⟩ := logdet_tangent_sandwich A g hA
    (fun e => mul_nonneg (hp e) (hR e).le) hG
  have hscore := (centered_expected_sandwich μ A p D hA hp hn hD h2).1
  have hintZ e : Integrable (Z e) μ :=
    (integral_logFraction_integrable μ (D e) (hD e) (h2 e)).sub (integrable_const _)
  have hintZ0 e : 0 ≤ (∫ ω, Z e ω ∂μ) := by
    unfold Z
    rw [integral_sub (integral_logFraction_integrable μ (D e) (hD e) (h2 e))
      (integrable_const _), integral_const, measureReal_univ_eq_one, one_smul]
    exact sub_nonneg.mpr (hLR e)
  have hmult ω e : g e * Real.exp (Z e ω) = p e * w (D e ω) := by
    have hz : 0 < 4 * R e := mul_pos (by norm_num) (hR e)
    simp only [g, Z, Real.exp_sub, exp_logFraction, Real.exp_log hz]
    field_simp [(hR e).ne']
    <;> ring
  have hl' ω : (∑ e, (g e * a e) * Z e ω) ≤
      score A p (fun e => D e ω) - (Real.log (info A (fun e => p e * R e)).det) := by
    have hPD : (info A (fun e => g e * Real.exp (Z e ω))).PosDef := by
      simp_rw [hmult]
      exact info_score_posdef A p _ hA hp hn
    have hh := hl (fun e => Z e ω) hPD
    simpa only [hmult] using hh
  have hconst : Integrable (fun _ : Ω => (Real.log (info A (fun e => p e * R e)).det)) μ := integrable_const _
  have hleftI e : Integrable (fun ω => (g e * a e) * Z e ω) μ := (hintZ e).const_mul _
  have hlI := integral_mono (integrable_finset_sum Finset.univ (fun e _ => hleftI e))
    (hscore.sub hconst) hl'
  change (∫ ω, ∑ e, (g e * a e) * Z e ω ∂μ) ≤ (∫ ω,
    score A p (fun e => D e ω) - (Real.log (info A (fun e => p e * R e)).det) ∂μ) at hlI
  rw [integral_finset_sum _ (fun e _ => hleftI e), integral_sub hscore hconst,
    integral_const, measureReal_univ_eq_one, one_smul] at hlI
  simp only [integral_const_mul] at hlI
  have hNonneg : 0 ≤ ∑ e, (g e * a e) * ∫ ω, Z e ω ∂μ :=
    Finset.sum_nonneg (fun e _ => mul_nonneg (mul_nonneg (mul_nonneg (hp e) (hR e).le)
      (ha e)) (hintZ0 e))
  have hu' ω : score A p (fun e => D e ω) - (Real.log (info A (fun e => p e * R e)).det) ≤
      (∑ e, a e * (p e * w (D e ω))) - Fintype.card I :=
    hu _ (info_score_posdef A p _ hA hp hn)
  have hrightI e : Integrable (fun ω => a e * (p e * w (D e ω))) μ :=
    ((integral_logistic_weight_integrable μ (D e) (hD e)).const_mul _).const_mul _
  have hsumR : Integrable (fun ω => ∑ e, a e * (p e * w (D e ω))) μ :=
    integrable_finset_sum _ (fun e _ => hrightI e)
  have hdim : Integrable (fun _ : Ω => (Fintype.card I : ℝ)) μ := integrable_const _
  have huI := integral_mono (hscore.sub hconst) (hsumR.sub hdim) hu'
  change (∫ ω, score A p (fun e => D e ω) - (Real.log (info A (fun e => p e * R e)).det) ∂μ) ≤
    (∫ ω, (∑ e, a e * (p e * w (D e ω))) - Fintype.card I ∂μ) at huI
  rw [integral_sub hscore hconst, integral_sub hsumR hdim, integral_finset_sum _ (fun e _ => hrightI e)]
    at huI
  simp only [integral_const, measureReal_univ_eq_one, one_smul, integral_const_mul] at huI
  have husum : (∑ e, a e * (p e * ∫ ω, w (D e ω) ∂μ)) ≤ (Fintype.card I : ℝ) * (K + 1) := by
    rw [← hs, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro e _
    have hr : (∫ ω, w (D e ω) ∂μ) ≤ (K+1) * R e := by
      apply (div_le_iff₀ (hR e)).mp
      linarith [hK e]
    calc
      _ ≤ a e * (p e * ((K+1) * R e)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (hp e)) (ha e)
      _ = _ := by dsimp [g]; ring
  unfold expectedScore
  constructor <;> nlinarith


noncomputable def geometricNominal (A : E → Matrix I I ℝ) (p : E → ℝ)
    (D : E → Ω → ℝ) : ℝ :=
  Real.log (info A (fun e => p e * geometric μ (D e))).det

lemma info_geometric_posdef (A : E → Matrix I I ℝ) (p : E → ℝ) (D : E → Ω → ℝ)
    (hA : ∀ e, (A e).PosSemidef) (hp : ∀ e, 0 ≤ p e)
    (hn : (info A (fun e => p e / 4)).PosDef) :
    (info A (fun e => p e * geometric μ (D e))).PosDef := by
  have h := info_posdef_rescale A (fun e => p e / 4) (fun e => 4 * geometric μ (D e)) hA
    (fun e => div_nonneg (hp e) (by norm_num)) (fun e => mul_pos (by norm_num) (geometric_pos μ _)) hn
  convert h using 2
  · funext e
    ring

lemma geometric_sandwich_of_ratio (A : E → Matrix I I ℝ) (p : E → ℝ)
    (D : E → Ω → ℝ) (K : ℝ)
    (hA : ∀ e, (A e).PosSemidef) (hp : ∀ e, 0 ≤ p e)
    (hn : (info A (fun e => p e / 4)).PosDef)
    (hD : ∀ e, Measurable (D e)) (h2 : ∀ e, Integrable (fun ω => (D e ω)^2) μ)
    (hK : ∀ e, (∫ ω, w (D e ω) ∂μ) / geometric μ (D e) - 1 ≤ K) :
    geometricNominal μ A p D ≤ expectedScore μ A p D ∧
    expectedScore μ A p D ≤ geometricNominal μ A p D + (Fintype.card I : ℝ) * K := by

  apply reference_sandwich_of_ratio μ A p D _ K hA hp hn hD h2
    (fun e => geometric_pos μ _) (fun e => ?_) hK
  unfold geometric
  rw [show 4 * (Real.exp (∫ ω, logFraction (D e ω) ∂μ) / 4) =
    Real.exp (∫ ω, logFraction (D e ω) ∂μ) by ring, Real.log_exp]

/-- Choosing a design by one deterministic D solve with geometric marginal
logistic weights loses only a fourth-moment controlled fraction. -/
theorem geometric_fourth_moment_solver_efficiency (A : E → Matrix I I ℝ) (p q : E → ℝ)
    (D : E → Ω → ℝ) (K : ℝ) (hA : ∀ e, (A e).PosSemidef)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ e, 0 ≤ q e)
    (hnp : (info A (fun e => p e / 4)).PosDef)
    (hnq : (info A (fun e => q e / 4)).PosDef)
    (hD : ∀ e, Measurable (D e))
    (h2 : ∀ e, Integrable (fun ω => (D e ω)^2) μ)
    (h4 : ∀ e, Integrable (fun ω => (D e ω)^4) μ)
    (hK : ∀ e, Real.exp ((∫ ω, (D e ω)^2 ∂μ) / 4) *
      (∫ ω, (D e ω)^4 ∂μ) / 32 ≤ K)
    (hOpt : geometricNominal μ A q D ≤ geometricNominal μ A p D) [Nonempty I] :
    Real.exp (-K) ≤
      Real.exp ((expectedScore μ A p D - expectedScore μ A q D) / Fintype.card I) := by
  have hR e := (geometric_fourth_ratio μ (D e) (hD e) (h2 e) (h4 e)).trans (hK e)
  have hP := (geometric_sandwich_of_ratio μ A p D K hA hp hnp hD h2 hR).1
  have hQ := (geometric_sandwich_of_ratio μ A q D K hA hq hnq hD h2 hR).2
  apply Real.exp_le_exp.mpr
  rw [le_div_iff₀ (by exact_mod_cast Fintype.card_pos)]
  nlinarith

lemma cosh_quartic_lower (x : ℝ) : 1 + x^2/2 + x^4/24 ≤ Real.cosh x := by
  have hn : ∀ n : ℕ, 0 ≤ x^(2*n)/(Nat.factorial (2*n):ℝ) := by
    intro n
    rw [pow_mul]
    exact div_nonneg (pow_nonneg (sq_nonneg _) _) (by positivity)
  rw [Real.cosh_eq_tsum]
  have h := (Real.hasSum_cosh x).summable.sum_le_tsum (Finset.range 3) (fun n _ => hn n)
  convert h using 1
  rw [show (3:ℕ) = 2 + 1 by norm_num, Finset.sum_range_succ,
    show (2:ℕ) = 1 + 1 by norm_num, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.factorial]
  <;> ring

lemma weight_quartic_upper (x : ℝ) : 4*w x ≤ 1 - x^2/4 + x^4/24 := by
  let t : ℝ := x^2/4
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hA : 4*w x = ((1 + Real.cosh x)/2)⁻¹ := by
    rw [w_eq, Real.cosh_eq]
    have hp1 := Real.exp_pos x
    have hp2 := Real.exp_pos (-x)
    field_simp
    <;> ring
  have h := cosh_quartic_lower x
  have hz : 1+t+t^2/3 ≤ (1+Real.cosh x)/2 := by
    dsimp [t]
    nlinarith
  have hp : 0 < 1+t+t^2/3 := by positivity
  have htInv : (1+t+t^2/3)⁻¹ ≤ 1 - t + 2*t^2/3 := by
    rw [inv_eq_one_div, div_le_iff₀ hp]
    have h3 := pow_nonneg ht 3
    have h4 := pow_nonneg ht 4
    nlinarith
  rw [hA]
  calc
    _ ≤ (1+t+t^2/3)⁻¹ := (inv_le_inv₀ (hp.trans_le hz) hp).mpr hz
    _ ≤ _ := htInv.trans_eq (by dsimp [t]; ring)

noncomputable def quadraticReference (D : Ω → ℝ) : ℝ :=
  Real.exp (-(∫ ω, (D ω)^2 ∂μ) / 4) / 4

lemma quadraticReference_pos (D : Ω → ℝ) : 0 < quadraticReference μ D := by
  unfold quadraticReference
  positivity

lemma quadraticReference_log_le (D : Ω → ℝ) (hD : Measurable D)
    (h2 : Integrable (fun ω => (D ω)^2) μ) :
    Real.log (4 * quadraticReference μ D) ≤ ∫ ω, logFraction (D ω) ∂μ := by
  have ha : Integrable (fun ω => -(D ω)^2/4) μ := by
    simpa only [div_eq_mul_inv, neg_mul, Pi.neg_apply] using h2.neg.mul_const (4:ℝ)⁻¹
  have hh := integral_mono ha (integral_logFraction_integrable μ D hD h2)
    (fun ω => centered_log_w (D ω))
  simp only [div_eq_mul_inv, integral_mul_const, integral_neg] at hh
  unfold quadraticReference
  rw [show 4 * (Real.exp (-(∫ ω, (D ω)^2 ∂μ) / 4) / 4) =
    Real.exp (-(∫ ω, (D ω)^2 ∂μ) / 4) by ring, Real.log_exp]
  simpa only [div_eq_mul_inv] using hh

lemma quadraticReference_ratio (D : Ω → ℝ) (hD : Measurable D)
    (h₂ : Integrable (fun ω => (D ω)^2) μ) (h₄ : Integrable (fun ω => (D ω)^4) μ) :
    (∫ ω, w (D ω) ∂μ) / quadraticReference μ D - 1 ≤
      Real.exp ((∫ ω, (D ω)^2 ∂μ) / 4) * (∫ ω, (D ω)^4 ∂μ) / 24 := by
  let m := ∫ ω, (D ω)^2 ∂μ
  let q := ∫ ω, (D ω)^4 ∂μ
  have hw := integral_logistic_weight_integrable μ D hD
  have hi₂ : Integrable (fun ω => (D ω)^2/4) μ := by
    simpa only [div_eq_mul_inv] using h₂.mul_const (4:ℝ)⁻¹
  have hi₄ : Integrable (fun ω => (D ω)^4/24) μ := by
    simpa only [div_eq_mul_inv] using h₄.mul_const (24:ℝ)⁻¹
  have hi₁ : Integrable (fun _ : Ω => (1:ℝ)) μ := integrable_const _
  have hi : Integrable (fun ω => 1 - (D ω)^2/4 + (D ω)^4/24) μ := (hi₁.sub hi₂).add hi₄
  have hiB := integral_mono (hw.const_mul 4) hi (fun ω => weight_quartic_upper (D ω))
  rw [integral_const_mul] at hiB
  have hInt : (∫ ω, (1 : ℝ) - (D ω)^2/4 + (D ω)^4/24 ∂μ) = 1 - m/4 + q/24 := by
    rw [show (∫ ω, (1 : ℝ) - (D ω)^2/4 + (D ω)^4/24 ∂μ) =
      (∫ ω, (1 : ℝ) - (D ω)^2/4 ∂μ) + (∫ ω, (D ω)^4/24 ∂μ) from
      integral_add (hi₁.sub hi₂) hi₄,
      integral_sub hi₁ hi₂, integral_const, measureReal_univ_eq_one, one_smul]
    simp only [m,q,div_eq_mul_inv,integral_mul_const]
  rw [hInt] at hiB
  have hiA : 4 * (∫ ω, w (D ω) ∂μ) - Real.exp (-m/4) ≤ q/24 := by
    linarith [Real.add_one_le_exp (-m/4)]
  change (∫ ω, w (D ω) ∂μ) / (Real.exp (-m/4)/4) - 1 ≤ Real.exp (m/4)*q/24
  calc
    _ = (4 * (∫ ω, w (D ω) ∂μ) - Real.exp (-m/4)) * (Real.exp (-m/4))⁻¹ := by
      field_simp [(Real.exp_pos (-m/4)).ne']
      <;> ring
    _ ≤ q/24 * (Real.exp (-m/4))⁻¹ := mul_le_mul_of_nonneg_right hiA (by positivity)
    _ = _ := by rw [← Real.exp_neg, neg_div, neg_neg]; ring

noncomputable def quadraticNominal (A : E → Matrix I I ℝ) (p : E → ℝ)
    (D : E → Ω → ℝ) : ℝ :=
  Real.log (info A (fun e => p e * quadraticReference μ (D e))).det

/-- Solve one deterministic logdet maximization with frequencies multiplied
by exp(-E contrast²/4)/4. A fourth-moment certificate bounds the prior risk of
this variance/moment-only choice, with no joint integration to select it. -/
theorem quadratic_reference_fourth_moment_solver_efficiency
    (A : E → Matrix I I ℝ) (p q : E → ℝ) (D : E → Ω → ℝ) (K η : ℝ)
    (hA : ∀ e, (A e).PosSemidef)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ e, 0 ≤ q e)
    (hnp : (info A (fun e => p e / 4)).PosDef)
    (hnq : (info A (fun e => q e / 4)).PosDef)
    (hD : ∀ e, Measurable (D e))
    (h2 : ∀ e, Integrable (fun ω => (D e ω)^2) μ)
    (h4 : ∀ e, Integrable (fun ω => (D e ω)^4) μ)
    (hK : ∀ e, Real.exp ((∫ ω, (D e ω)^2 ∂μ) / 4) *
      (∫ ω, (D e ω)^4 ∂μ) / 24 ≤ K)
    (hOpt : quadraticNominal μ A q D ≤ quadraticNominal μ A p D + (Fintype.card I : ℝ) * η)
    [Nonempty I] :
    Real.exp (-K-η) ≤
      Real.exp ((expectedScore μ A p D - expectedScore μ A q D) / Fintype.card I) := by
  have hR e := (quadraticReference_ratio μ (D e) (hD e) (h2 e) (h4 e)).trans (hK e)
  have hRef e := quadraticReference_pos μ (D e)
  have hLog e := quadraticReference_log_le μ (D e) (hD e) (h2 e)
  have hP := (reference_sandwich_of_ratio μ A p D _ K hA hp hnp hD h2 hRef hLog hR).1
  have hQ := (reference_sandwich_of_ratio μ A q D _ K hA hq hnq hD h2 hRef hLog hR).2
  change quadraticNominal μ A p D ≤ _ at hP
  change _ ≤ quadraticNominal μ A q D + _ at hQ
  apply Real.exp_le_exp.mpr
  rw [le_div_iff₀ (by exact_mod_cast Fintype.card_pos)]
  nlinarith

theorem grounded_bradley_terry_moment_d_efficiency (p q : E → ℝ)
    (u v : E → Option I) (θ : Option I → Ω → ℝ) (K η : ℝ)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ e, 0 ≤ q e)
    (hnp : (info (fun e => groundEdge (u e) (v e)) (fun e => p e / 4)).PosDef)
    (hnq : (info (fun e => groundEdge (u e) (v e)) (fun e => q e / 4)).PosDef)
    (hθ : ∀ i, Measurable (θ i))
    (h2 : ∀ e, Integrable (fun ω => (compareGap u v θ e ω)^2) μ)
    (h4 : ∀ e, Integrable (fun ω => (compareGap u v θ e ω)^4) μ)
    (hK : ∀ e, Real.exp ((∫ ω, (compareGap u v θ e ω)^2 ∂μ) / 4) *
      (∫ ω, (compareGap u v θ e ω)^4 ∂μ) / 24 ≤ K)
    (hOpt : quadraticNominal μ (fun e => groundEdge (u e) (v e)) q (compareGap u v θ) ≤
      quadraticNominal μ (fun e => groundEdge (u e) (v e)) p (compareGap u v θ) +
      (Fintype.card I : ℝ) * η) [Nonempty I] :
    let A := fun e => groundEdge (u e) (v e)
    let D := compareGap u v θ
    Real.exp (-K-η) ≤
      Real.exp ((expectedScore μ A p D - expectedScore μ A q D) / Fintype.card I) := by
  exact quadratic_reference_fourth_moment_solver_efficiency μ _ p q (compareGap u v θ) K η
    (fun e => groundEdge_psd (u e) (v e)) hp hq hnp hnq
    (fun e => (hθ (u e)).sub (hθ (v e))) h2 h4 hK hOpt

theorem grounded_bradley_terry_geometric_d_efficiency (p q : E → ℝ)
    (u v : E → Option I) (θ : Option I → Ω → ℝ) (K : ℝ)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ e, 0 ≤ q e)
    (hnp : (info (fun e => groundEdge (u e) (v e)) (fun e => p e / 4)).PosDef)
    (hnq : (info (fun e => groundEdge (u e) (v e)) (fun e => q e / 4)).PosDef)
    (hθ : ∀ i, Measurable (θ i))
    (h2 : ∀ e, Integrable (fun ω => (compareGap u v θ e ω)^2) μ)
    (h4 : ∀ e, Integrable (fun ω => (compareGap u v θ e ω)^4) μ)
    (hK : ∀ e, Real.exp ((∫ ω, (compareGap u v θ e ω)^2 ∂μ) / 4) *
      (∫ ω, (compareGap u v θ e ω)^4 ∂μ) / 32 ≤ K)
    (hOpt : geometricNominal μ (fun e => groundEdge (u e) (v e)) q (compareGap u v θ) ≤
      geometricNominal μ (fun e => groundEdge (u e) (v e)) p (compareGap u v θ))
    [Nonempty I] :
    let A := fun e => groundEdge (u e) (v e)
    let D := compareGap u v θ
    Real.exp (-K) ≤
      Real.exp ((expectedScore μ A p D - expectedScore μ A q D) / Fintype.card I) := by
  exact geometric_fourth_moment_solver_efficiency μ _ p q (compareGap u v θ) K
    (fun e => groundEdge_psd (u e) (v e)) hp hq hnp hnq
    (fun e => (hθ (u e)).sub (hθ (v e))) h2 h4 hK hOpt

end RobustD

#print axioms RobustD.grounded_bradley_terry_geometric_d_efficiency
#print axioms RobustD.grounded_bradley_terry_moment_d_efficiency
