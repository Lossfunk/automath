import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Matrix
open scoped BigOperators Real Matrix

namespace RobustD

variable {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E]

noncomputable def info (A : E → Matrix I I ℝ) (w : E → ℝ) : Matrix I I ℝ :=
  ∑ e, w e • A e

lemma diag_nonneg {A : Matrix I I ℝ} (hA : A.PosSemidef) (i : I) : 0 ≤ A i i := by
  simpa [Matrix.mulVec_single_one, single_dotProduct] using hA.2 (Pi.single i (1:ℝ))

lemma wlogexp (a z : E → ℝ) (ha : ∀ e, 0 ≤ a e) (hs : ∑ e, a e = 1) :
    (∑ e, a e * z e) ≤ Real.log (∑ e, a e * Real.exp (z e)) := by
  let s := ∑ e, a e * z e
  have h := Finset.sum_le_sum (s := Finset.univ) (fun e _ =>
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z e - s)) (ha e))
  have hl : (∑ e, a e * (z e - s + 1)) = 1 := by
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hs]
    dsimp [s]
    ring
  have hr : (∑ e, a e * Real.exp (z e - s)) = (∑ e, a e * Real.exp (z e)) / Real.exp s := by
    simpa only [Real.exp_sub, mul_div_assoc, Finset.sum_div]
  rw [hl,hr] at h
  apply Real.exp_le_exp.mp
  have hs' : Real.exp s ≤ ∑ e, a e * Real.exp (z e) := by
    simpa using (le_div_iff₀ (Real.exp_pos s)).mp h
  rw [Real.exp_log ((Real.exp_pos s).trans_le hs')]
  exact hs'

lemma trace_eigen {B : Matrix I I ℝ} (hB : B.IsHermitian) :
    B.trace = ∑ i, hB.eigenvalues i := by
  let U : Matrix I I ℝ := hB.eigenvectorUnitary
  have hU : star U * U = 1 := unitary.coe_star_mul_self hB.eigenvectorUnitary
  calc B.trace = (U * Matrix.diagonal hB.eigenvalues * star U).trace := by
        congr 1
        simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hB.spectral_theorem
    _ = ∑ i, hB.eigenvalues i := by
        rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]

lemma logdet_eigen {B : Matrix I I ℝ} (hB : B.PosDef) :
    Real.log B.det = ∑ i, Real.log (hB.1.eigenvalues i) := by
  rw [hB.1.det_eq_prod_eigenvalues, Real.log_prod]
  · rfl
  · exact fun i _ => (hB.eigenvalues_pos i).ne'

lemma logdet_upper_one {B : Matrix I I ℝ} (hB : B.PosDef) :
    Real.log B.det ≤ B.trace - Fintype.card I := by
  rw [logdet_eigen hB, trace_eigen hB.1]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Real.log_le_sub_one_of_pos (hB.eigenvalues_pos i))
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ] using h

lemma logdet_lower_one (P : E → Matrix I I ℝ) (z : E → ℝ)
    (hP : ∀ e, (P e).PosSemidef) (hs : ∑ e, P e = 1)
    (hB : (info P (fun e => Real.exp (z e))).PosDef) :
    (∑ e, (P e).trace * z e) ≤ Real.log (info P (fun e => Real.exp (z e))).det := by
  let U : Matrix I I ℝ := hB.1.eigenvectorUnitary
  let Q e := star U * P e * U
  have hu : star U * U = 1 := unitary.coe_star_mul_self hB.1.eigenvectorUnitary
  have huu : U * star U = 1 := unitary.coe_mul_star_self hB.1.eigenvectorUnitary
  have hQ e : (Q e).PosSemidef := (hP e).conjTranspose_mul_mul_same U
  have hS : ∑ e, Q e = 1 := by
    simp_rw [Q, ← Matrix.sum_mul, ← Matrix.mul_sum, hs, Matrix.mul_one, hu]
  have hT : info Q (fun e => Real.exp (z e)) = Matrix.diagonal hB.1.eigenvalues := by
    calc info Q (fun e => Real.exp (z e)) =
          star U * info P (fun e => Real.exp (z e)) * U := by
            simp only [info, Q, Matrix.mul_sum, Matrix.sum_mul,
              Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := by
            simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hB.1.star_mul_self_mul_eq_diagonal
  have hTr e : (Q e).trace = (P e).trace := by
    simp only [Q, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, huu, Matrix.one_mul]
  have hEach i : (∑ e, Q e i i * z e) ≤ Real.log (hB.1.eigenvalues i) := by
    have hqsum : ∑ e, Q e i i = 1 := by
      simpa only [Matrix.sum_apply, Matrix.one_apply, ite_true] using
        congrArg (fun B : Matrix I I ℝ => B i i) hS
    have ht : ∑ e, Q e i i * Real.exp (z e) = hB.1.eigenvalues i := by
      simpa only [info, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm,
        Matrix.diagonal_apply_eq] using congrArg (fun B : Matrix I I ℝ => B i i) hT
    rw [← ht]
    exact wlogexp (fun e => Q e i i) z (fun e => diag_nonneg (hQ e) i) hqsum
  rw [logdet_eigen hB]
  calc
    (∑ e, (P e).trace * z e) = ∑ e, ∑ i, Q e i i * z e := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_mul, ← hTr]
      rfl
    _ = ∑ i, ∑ e, Q e i i * z e := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hEach i)

/-- Symmetric whitening of a positive-definite reference information matrix. -/
theorem exists_whitener {M : Matrix I I ℝ} (hM : M.PosDef) :
    ∃ S : Matrix I I ℝ, S.IsHermitian ∧ IsUnit S ∧ S * M * S = 1 := by
  let R := hM.posSemidef.sqrt
  have hR : Rᴴ = R := hM.posSemidef.posSemidef_sqrt.1
  have hRR : R * R = M := hM.posSemidef.sqrt_mul_self
  have hr : IsUnit R.det := by
    apply IsUnit.mk0
    intro h
    have hm := congrArg Matrix.det hRR
    rw [Matrix.det_mul,h,mul_zero] at hm
    exact hM.det_pos.ne' hm.symm
  have rInv : R * R⁻¹ = 1 := R.mul_nonsing_inv hr
  have invR : R⁻¹ * R = 1 := R.nonsing_inv_mul hr
  refine ⟨R⁻¹, ?_, isUnit_nonsing_inv_iff.mpr ((isUnit_iff_isUnit_det _).mpr hr), ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hR]
  · rw [← hRR, ← Matrix.mul_assoc, invR, Matrix.one_mul, rInv]

lemma info_whiten (A : E → Matrix I I ℝ) (w : E → ℝ) (S : Matrix I I ℝ) :
    info (fun e => S * A e * S) w = S * info A w * S := by
  simp only [info, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma logdet_whiten {M B S : Matrix I I ℝ} (hM : M.PosDef) (hB : B.PosDef)
    (hs : S * M * S = 1) :
    Real.log (S * B * S).det = Real.log B.det - Real.log M.det := by
  have h := congrArg Matrix.det hs
  simp only [Matrix.det_mul, Matrix.det_one] at h
  have h' : S.det * B.det * S.det = B.det / M.det := by
    apply (eq_div_iff hM.det_pos.ne').2
    calc S.det * B.det * S.det * M.det = B.det * (S.det * M.det * S.det) := by ring
      _ = B.det := by rw [h, mul_one]
  rw [Matrix.det_mul, Matrix.det_mul, h', Real.log_div hB.det_pos.ne' hM.det_pos.ne']

lemma psd_smul {M : Matrix I I ℝ} (h : M.PosSemidef) {a : ℝ} (ha : 0 ≤ a) :
    (a • M).PosSemidef := by
  refine ⟨Matrix.IsHermitian.ext (fun i j => ?_), fun x => ?_⟩
  · simp only [Matrix.smul_apply, smul_eq_mul, star_trivial]
    congr 1
    exact h.1.apply i j
  · rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg ha (h.2 x)

/-- The same nonnegative leverage coefficients give an affine lower support
in log weights and an affine upper support in ordinary weights. -/
theorem logdet_tangent_sandwich (A : E → Matrix I I ℝ) (g : E → ℝ)
    (hA : ∀ e, (A e).PosSemidef)
    (hg : ∀ e, 0 ≤ g e) (hM : (info A g).PosDef) :
    ∃ a : E → ℝ, (∀ e, a e = ((info A g)⁻¹ * A e).trace) ∧ (∀ e, 0 ≤ a e) ∧ (∑ e, g e * a e = Fintype.card I) ∧
      (∀ z : E → ℝ, (info A (fun e => g e * Real.exp (z e))).PosDef →
        (∑ e, (g e * a e) * z e) ≤
          Real.log (info A (fun e => g e * Real.exp (z e))).det -
            Real.log (info A g).det) ∧
      (∀ w : E → ℝ, (info A w).PosDef →
        Real.log (info A w).det - Real.log (info A g).det ≤
          (∑ e, a e * w e) - Fintype.card I) := by
  obtain ⟨S,hS,hu,hw⟩ := exists_whitener hM
  let Q e := S * A e * S
  let P e := g e • Q e
  have hsQ e : (Q e).PosSemidef := by
    simpa only [hS.eq] using (hA e).conjTranspose_mul_mul_same S
  have hp e : (P e).PosSemidef := psd_smul (hsQ e) (hg e)
  have hpSum : ∑ e, P e = 1 := (info_whiten A g S).trans hw
  have hinfoQ (w : E → ℝ) (hW : (info A w).PosDef) : (info Q w).PosDef := by
    rw [info_whiten A w S]
    simpa only [hS.eq] using hW.conjTranspose_mul_mul_same
      (B := S) (mulVec_injective_iff_isUnit.mpr hu)
  have hSS : S * S = (info A g)⁻¹ := by
    have hsDet : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hu
    have hinvM : IsUnit (info A g).det := (isUnit_iff_isUnit_det _).mp hM.isUnit
    have hSM : S * info A g = S⁻¹ := by
      rw [← Matrix.mul_nonsing_inv_cancel_right S (S * info A g) hsDet, hw, Matrix.one_mul]
    have hz : (S * S) * info A g = 1 := by
      rw [Matrix.mul_assoc,hSM,Matrix.mul_nonsing_inv S hsDet]
    rw [← Matrix.mul_nonsing_inv_cancel_right _ (S * S) hinvM, hz, Matrix.one_mul]
  refine ⟨fun e => (Q e).trace, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    change (S * A e * S).trace = _
    rw [Matrix.trace_mul_cycle, hSS]
  · intro e
    exact Finset.sum_nonneg (fun i _ => diag_nonneg (hsQ e) i)
  · have h := congrArg Matrix.trace hpSum
    simpa only [P, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one] using h
  · intro z hz
    have hq : info P (fun e => Real.exp (z e)) =
        info Q (fun e => g e * Real.exp (z e)) := by
      simp only [info, P, smul_smul, mul_comm]
    have hpZ : (info P (fun e => Real.exp (z e))).PosDef := hq ▸ hinfoQ _ hz
    have hl := logdet_lower_one P z hp hpSum hpZ
    rw [hq, info_whiten A _ S, logdet_whiten hM hz hw] at hl
    simpa only [P, Matrix.trace_smul, smul_eq_mul] using hl
  · intro w hW
    have hb := logdet_upper_one (hinfoQ w hW)
    rw [info_whiten A w S, logdet_whiten hM hW hw, ← info_whiten A w S] at hb
    simpa only [info, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, mul_comm] using hb

noncomputable def w (x : ℝ) : ℝ := (4 * Real.cosh (x/2)^2)⁻¹

lemma w_pos (x : ℝ) : 0 < w x := by
  unfold w
  positivity

lemma w_eq (x : ℝ) : w x = (2 + Real.exp x + Real.exp (-x))⁻¹ := by
  unfold w
  congr 1
  rw [Real.cosh_eq]
  have hp : Real.exp (x/2) * Real.exp (-(x/2)) = 1 := by
    rw [← Real.exp_add]
    simp
  have h1 : Real.exp (x/2) ^ 2 = Real.exp x := by
    rw [pow_two, ←Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (-(x/2)) ^ 2 = Real.exp (-x) := by
    rw [pow_two, ←Real.exp_add]
    congr 1
    ring
  nlinarith only [hp,h1,h2]

lemma continuous_w : Continuous w := by
  unfold w
  apply Continuous.inv₀ (by fun_prop)
  intro x
  have := Real.cosh_pos (x/2)
  positivity

lemma w_le (x : ℝ) : w x ≤ 1/4 := by
  unfold w
  have hl : 1 ≤ Real.cosh (x/2) := by
    rw [Real.cosh_eq]
    have h := Real.add_one_le_exp (x/2)
    have h' := Real.add_one_le_exp (-(x/2))
    linarith
  have hp : 0 < 4 * Real.cosh (x / 2) ^ 2 := by positivity
  have h : 4 ≤ 4 * Real.cosh (x / 2) ^ 2 := by nlinarith
  simpa only [one_div] using (inv_le_inv₀ hp (by norm_num : (0:ℝ) < 4)).mpr h

lemma centered_log_w (x : ℝ) : -x^2/4 ≤ Real.log (4*w x) := by
  have hl : Real.log (Real.cosh (x/2)) ≤ (x/2)^2/2 :=
    (Real.log_le_iff_le_exp (Real.cosh_pos _)).2 (Real.cosh_le_exp_half_sq _)
  have hw : 4*w x = (Real.cosh (x/2)^2)⁻¹ := by
    unfold w
    rw [mul_inv]
    ring
  rw [hw,Real.log_inv,Real.log_pow]
  linarith

noncomputable def score (A : E → Matrix I I ℝ) (p : E → ℝ) (D : E → ℝ) : ℝ :=
  Real.log (info A (fun e => p e * w (D e))).det

noncomputable def nominal (A : E → Matrix I I ℝ) (p : E → ℝ) : ℝ :=
  Real.log (info A (fun e => p e / 4)).det

lemma score_le_nominal (A : E → Matrix I I ℝ) (p D : E → ℝ)
    (hA : ∀ e, (A e).PosSemidef) (hp : ∀ e, 0 ≤ p e)
    (hn : (info A (fun e => p e / 4)).PosDef)
    (hD : (info A (fun e => p e * w (D e))).PosDef) :
    score A p D ≤ nominal A p := by
  obtain ⟨a,_,ha,hs,_,ht⟩ := logdet_tangent_sandwich A (fun e => p e / 4) hA
    (fun e => div_nonneg (hp e) (by norm_num)) hn
  have h := ht _ hD
  have h' : (∑ e, a e * (p e * w (D e))) ≤ Fintype.card I := by
    rw [← hs]
    apply Finset.sum_le_sum
    intro e _
    have he : p e * w (D e) ≤ p e / 4 := by
      calc p e * w (D e) ≤ p e * (1/4) := mul_le_mul_of_nonneg_left (w_le (D e)) (hp e)
        _ = p e / 4 := by ring
    rw [mul_comm (p e / 4)]
    exact mul_le_mul_of_nonneg_left he (ha e)
  unfold score nominal
  linarith

lemma centered_pointwise (A : E → Matrix I I ℝ) (p : E → ℝ)
    (hA : ∀ e, (A e).PosSemidef) (hp : ∀ e, 0 ≤ p e)
    (hn : (info A (fun e => p e / 4)).PosDef) :
    ∃ lev : E → ℝ, (∀ e, lev e = p e / 4 * ((info A (fun e => p e / 4))⁻¹ * A e).trace) ∧ (∀ e, 0 ≤ lev e) ∧ (∑ e, lev e = Fintype.card I) ∧
      (∀ D : E → ℝ, (info A (fun e => p e * w (D e))).PosDef →
        nominal A p - (∑ e, lev e * (D e)^2 / 4) ≤ score A p D) := by
  obtain ⟨a,hform,ha,hs,hl,_⟩ := logdet_tangent_sandwich A (fun e => p e / 4) hA
    (fun e => div_nonneg (hp e) (by norm_num)) hn
  let lev' e := (p e / 4) * a e
  refine ⟨lev',fun e => congrArg ((p e / 4) * ·) (hform e),fun e => mul_nonneg (div_nonneg (hp e) (by norm_num)) (ha e), hs, ?_⟩
  intro D hD
  let z e := Real.log (4 * w (D e))
  have ht : (fun e => p e / 4 * Real.exp (z e)) = fun e => p e * w (D e) := by
    funext e
    rw [show z e = Real.log (4 * w (D e)) from rfl,
      Real.exp_log (mul_pos (by norm_num) (w_pos (D e)))]
    ring
  have h := hl z (ht.symm ▸ hD)
  simp only [ht] at h
  have hv : -(∑ e, lev' e * (D e)^2 / 4) ≤ ∑ e, lev' e * z e := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro e _
    calc
      -(lev' e * (D e)^2 / 4) = lev' e * (-(D e)^2 / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (centered_log_w (D e))
        (mul_nonneg (div_nonneg (hp e) (by norm_num)) (ha e))
  unfold nominal score
  change (∑ e, lev' e * z e) ≤ _ at h
  linarith

lemma quad_info (A : E → Matrix I I ℝ) (g : E → ℝ) (x : I → ℝ) :
    star x ⬝ᵥ ((info A g) *ᵥ x) = ∑ e, g e * (star x ⬝ᵥ (A e *ᵥ x)) := by
  classical
  unfold info
  induction (Finset.univ : Finset E) using Finset.induction_on with
  | empty => simp
  | insert e s he ih =>
    rw [Finset.sum_insert he, Finset.sum_insert he, Matrix.add_mulVec, dotProduct_add,
      Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul, ih]

theorem info_posdef_rescale (A : E → Matrix I I ℝ) (g r : E → ℝ)
    (hA : ∀ e, (A e).PosSemidef) (hg : ∀ e, 0 ≤ g e) (hr : ∀ e, 0 < r e)
    (hM : (info A g).PosDef) : (info A (fun e => g e * r e)).PosDef := by
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial, info, Matrix.sum_apply, Matrix.smul_apply]
    exact Finset.sum_congr rfl (fun e _ => congrArg (fun x => (g e * r e) • x)
      ((hA e).1.apply i j))
  · intro x hx
    rw [quad_info]
    have hpos := hM.2 x hx
    rw [quad_info] at hpos
    have hExist : ∃ e, 0 < g e * (star x ⬝ᵥ (A e *ᵥ x)) := by
      by_contra! h
      have h' : (∑ e, g e * (star x ⬝ᵥ (A e *ᵥ x))) ≤ 0 :=
        Finset.sum_nonpos (fun e _ => h e)
      exact (not_lt_of_ge h') hpos
    obtain ⟨e, he⟩ := hExist
    apply Finset.sum_pos' (fun e _ => mul_nonneg (mul_nonneg (hg e) (hr e).le) ((hA e).2 x))
    refine ⟨e, Finset.mem_univ _, ?_⟩
    rw [mul_right_comm]
    exact mul_pos he (hr e)

lemma info_score_posdef (A : E → Matrix I I ℝ) (p D : E → ℝ)
    (hA : ∀ e, (A e).PosSemidef) (hp : ∀ e, 0 ≤ p e)
    (hn : (info A (fun e => p e / 4)).PosDef) :
    (info A (fun e => p e * w (D e))).PosDef := by
  have h := info_posdef_rescale A (fun e => p e / 4) (fun e => 4 * w (D e)) hA
    (fun e => div_nonneg (hp e) (by norm_num)) (fun e => mul_pos (by norm_num) (w_pos _)) hn
  convert h using 2
  · funext e
    ring

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

noncomputable def expectedScore (A : E → Matrix I I ℝ) (p : E → ℝ)
    (D : E → Ω → ℝ) : ℝ := ∫ ω, score A p (fun e => D e ω) ∂μ

lemma measurable_score (A : E → Matrix I I ℝ) (p : E → ℝ)
    (D : E → Ω → ℝ) (hD : ∀ e, Measurable (D e)) :
    Measurable (fun ω => score A p (fun e => D e ω)) := by
  unfold score
  apply Real.measurable_log.comp
  have hc : Continuous (fun T : E → ℝ => (info A (fun e => p e * w (T e))).det) := by
    apply Continuous.matrix_det
    unfold info
    apply continuous_finset_sum
    intro e _
    exact ((continuous_const.mul ((continuous_w).comp (continuous_apply e))).smul continuous_const)
  exact hc.measurable.comp (measurable_pi_lambda _ hD)

/-- Integrability and a priori D-optimality guarantee using only the individual
second moments of the logistic contrasts, with arbitrary dependence. -/
theorem centered_expected_sandwich (A : E → Matrix I I ℝ) (p : E → ℝ)
    (D : E → Ω → ℝ) (hA : ∀ e, (A e).PosSemidef) (hp : ∀ e, 0 ≤ p e)
    (hn : (info A (fun e => p e / 4)).PosDef)
    (hD : ∀ e, Measurable (D e)) (h2 : ∀ e, Integrable (fun ω => (D e ω)^2) μ) :
    Integrable (fun ω => score A p (fun e => D e ω)) μ ∧
    ∃ lev : E → ℝ, (∀ e, lev e = p e / 4 * ((info A (fun e => p e / 4))⁻¹ * A e).trace) ∧ (∀ e, 0 ≤ lev e) ∧ (∑ e, lev e = Fintype.card I) ∧
      nominal A p - (∑ e, lev e * (∫ ω, (D e ω)^2 ∂μ) / 4) ≤ expectedScore μ A p D ∧
      expectedScore μ A p D ≤ nominal A p := by
  obtain ⟨lev,hform,hlev,hs,hl⟩ := centered_pointwise A p hA hp hn
  let err : Ω → ℝ := fun ω => ∑ e, lev e * (D e ω)^2 / 4
  let num e (ω : Ω) := lev e * (D e ω)^2 / 4
  have hint e : Integrable (num e) μ := by
    simpa only [num, div_eq_mul_inv] using ((h2 e).const_mul (lev e)).mul_const (4:ℝ)⁻¹
  have hErr : Integrable err μ := integrable_finset_sum _ (fun e _ => hint e)
  have hErrInt : (∫ ω, err ω ∂μ) = ∑ e, lev e * (∫ ω, (D e ω)^2 ∂μ) / 4 := by
    change (∫ ω, ∑ e, num e ω ∂μ) = _
    rw [integral_finset_sum _ (fun e _ => hint e)]
    apply Finset.sum_congr rfl
    intro e _
    simp only [num, div_eq_mul_inv, integral_mul_const, integral_const_mul]
  have lower ω : nominal A p - err ω ≤ score A p (fun e => D e ω) :=
    hl (fun e => D e ω) (info_score_posdef A p _ hA hp hn)
  have upper ω : score A p (fun e => D e ω) ≤ nominal A p :=
    score_le_nominal A p (fun e => D e ω) hA hp hn (info_score_posdef A p _ hA hp hn)
  have errpos ω : 0 ≤ err ω := Finset.sum_nonneg (fun e _ =>
    div_nonneg (mul_nonneg (hlev e) (sq_nonneg _)) (by norm_num))
  have hscore : Integrable (fun ω => score A p (fun e => D e ω)) μ := by
    refine ((integrable_const |nominal A p|).add hErr).mono'
      (measurable_score A p D hD).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro ω
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor
    · have hv := neg_abs_le (nominal A p)
      change -(|nominal A p| + err ω) ≤ score A p (fun e => D e ω)
      linarith [lower ω]
    · have hv := le_abs_self (nominal A p)
      change score A p (fun e => D e ω) ≤ |nominal A p| + err ω
      linarith [upper ω,errpos ω]
  have hconstant : Integrable (fun _ : Ω => nominal A p) μ := integrable_const _
  have hb := integral_mono (hconstant.sub hErr) hscore lower
  change (∫ ω, nominal A p - err ω ∂μ) ≤ _ at hb
  rw [integral_sub hconstant hErr, integral_const, measureReal_univ_eq_one, one_smul, hErrInt] at hb
  have hU := integral_mono hscore hconstant upper
  rw [integral_const, measureReal_univ_eq_one, one_smul] at hU
  exact ⟨hscore,lev,hform,hlev,hs,hb,hU⟩

theorem centered_nominal_design_efficiency (A : E → Matrix I I ℝ) (p q : E → ℝ)
    (D : E → Ω → ℝ) (hA : ∀ e, (A e).PosSemidef)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ e, 0 ≤ q e)
    (hnp : (info A (fun e => p e / 4)).PosDef)
    (hnq : (info A (fun e => q e / 4)).PosDef)
    (hD : ∀ e, Measurable (D e)) (h2 : ∀ e, Integrable (fun ω => (D e ω)^2) μ)
    (hNominal : nominal A q ≤ nominal A p) [Nonempty I] :
    ∃ lev : E → ℝ, (∀ e, lev e = p e / 4 * ((info A (fun e => p e / 4))⁻¹ * A e).trace) ∧ (∀ e, 0 ≤ lev e) ∧ (∑ e, lev e = Fintype.card I) ∧
      Real.exp (-(∑ e, lev e * (∫ ω, (D e ω)^2 ∂μ) / 4) / Fintype.card I)
        ≤ Real.exp ((expectedScore μ A p D - expectedScore μ A q D) / Fintype.card I) := by
  obtain ⟨_,lev,hform,hlev,hs,hL,_⟩ := centered_expected_sandwich μ A p D hA hp hnp hD h2
  obtain ⟨_,_,_,_,_,_,hU⟩ := centered_expected_sandwich μ A q D hA hq hnq hD h2
  refine ⟨lev,hform,hlev,hs,Real.exp_le_exp.mpr ?_⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

/-- The root vertex is `none`; other vertices are `some i`. -/
def groundProfile (u v : Option I) (i : I) : ℝ :=
  (if u = some i then 1 else 0) - (if v = some i then 1 else 0)

/-- The Fisher contribution of an edge, without its planned frequency or
its logistic information scalar. -/
def groundEdge (u v : Option I) : Matrix I I ℝ :=
  fun i j => groundProfile u v i * groundProfile u v j

lemma groundEdge_psd (u v : Option I) : (groundEdge u v).PosSemidef := by
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    simp [groundEdge, mul_comm]
  · intro x
    have hmv (i : I) : ((groundEdge u v) *ᵥ x) i =
        groundProfile u v i * (groundProfile u v ⬝ᵥ x) := by
      simp only [Matrix.mulVec, groundEdge, dotProduct, Finset.mul_sum, mul_assoc]
    have hz : (star x ⬝ᵥ ((groundEdge u v) *ᵥ x)) = (groundProfile u v ⬝ᵥ x)^2 := by
      simp only [dotProduct, hmv, Pi.star_apply, star_trivial, pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hz]
    positivity

def compareGap (u v : E → Option I) (θ : Option I → Ω → ℝ) (e : E) (ω : Ω) : ℝ :=
  θ (u e) ω - θ (v e) ω

lemma w_logistic (x : ℝ) :
    w x = (1 / (1 + Real.exp (-x))) * (1 - 1 / (1 + Real.exp (-x))) := by
  rw [w_eq, Real.exp_neg]
  let t := Real.exp x
  have hp : 0 < t := Real.exp_pos x
  have h1 : 0 < 1 + t⁻¹ := by positivity
  have h2 : 0 < 2 + t + t⁻¹ := by positivity
  change (2 + t + t⁻¹)⁻¹ = (1 / (1 + t⁻¹)) * (1 - 1 / (1 + t⁻¹))
  field_simp [hp.ne', h1.ne', h2.ne']
  <;> ring

/-- Exact pseudo-Bayesian D-efficiency for the grounded Bradley–Terry
logistic comparison information; actual scores may have any dependence. -/
theorem grounded_bradley_terry_d_efficiency (p q : E → ℝ)
    (u v : E → Option I) (θ : Option I → Ω → ℝ)
    (hp : ∀ e, 0 ≤ p e) (hq : ∀ e, 0 ≤ q e)
    (hnp : (info (fun e => groundEdge (u e) (v e)) (fun e => p e / 4)).PosDef)
    (hnq : (info (fun e => groundEdge (u e) (v e)) (fun e => q e / 4)).PosDef)
    (hθ : ∀ i, Measurable (θ i))
    (h2 : ∀ e, Integrable (fun ω => (compareGap u v θ e ω)^2) μ)
    (hNominal : nominal (fun e => groundEdge (u e) (v e)) q ≤
      nominal (fun e => groundEdge (u e) (v e)) p) [Nonempty I] :
    let A := fun e => groundEdge (u e) (v e)
    let D := compareGap u v θ
    let M := info A (fun e => p e / 4)
    let lev := fun e => p e / 4 * (M⁻¹ * A e).trace
    (∀ e, 0 ≤ lev e) ∧ (∑ e, lev e = Fintype.card I) ∧
      Real.exp (-(∑ e, lev e * (∫ ω, (D e ω)^2 ∂μ) / 4) / Fintype.card I)
        ≤ Real.exp ((expectedScore μ A p D - expectedScore μ A q D) / Fintype.card I) := by
  dsimp only
  obtain ⟨lev,hform,hlev,hs,h⟩ := centered_nominal_design_efficiency μ _
    p q (compareGap u v θ) (fun e => groundEdge_psd (u e) (v e)) hp hq hnp hnq
    (fun e => (hθ (u e)).sub (hθ (v e))) h2 hNominal
  simpa only [← hform] using And.intro hlev (And.intro hs h)

end RobustD
#print axioms RobustD.centered_nominal_design_efficiency

#print axioms RobustD.w_logistic
#print axioms RobustD.logdet_tangent_sandwich
#print axioms RobustD.grounded_bradley_terry_d_efficiency
