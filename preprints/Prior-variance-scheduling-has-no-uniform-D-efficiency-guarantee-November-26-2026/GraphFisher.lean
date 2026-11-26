import ExpectedThomson
import ContrastRestriction

namespace ConstructiveA
open scoped BigOperators Matrix
open Matrix CenteredTrace ExpectedThomson

structure EdgeFamily (E I : Type*) where
  src : E → I
  dst : E → I
  separates : ∀ z : I → ℝ, (∀ e, z (src e) = z (dst e)) → ∀ i j, z i = z j

variable {E I : Type*} [Fintype E] [Fintype I] [DecidableEq I] [Nonempty I]

noncomputable def direction (g : EdgeFamily E I) (e : E) :=
  contrastForm (g.src e) (g.dst e)

noncomputable def fisher (g : EdgeFamily E I) (c : E → ℝ) : Matrix I I ℝ :=
  fun i j => ∑ e, c e * contrast (g.src e) (g.dst e) i * contrast (g.src e) (g.dst e) j

omit [Nonempty I] in
lemma fisher_row (g : EdgeFamily E I) (c : E → ℝ) (i : I) :
    ∑ j, fisher g c i j = 0 := by
  simp only [fisher]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,contrast_sum,mul_zero,Finset.sum_const_zero]

omit [Fintype I] [Nonempty I] in
lemma fisher_symm (g : EdgeFamily E I) (c : E → ℝ) : (fisher g c)ᵀ = fisher g c := by
  ext i j
  simp only [transpose_apply,fisher]
  exact Finset.sum_congr rfl fun e _ => by ring

omit [Nonempty I] in
lemma fisher_mv (g : EdgeFamily E I) (c : E → ℝ) (y : I → ℝ) (i : I) :
    (fisher g c *ᵥ y) i = ∑ e, c e * contrast (g.src e) (g.dst e) i * direction g e y := by
  simp only [Matrix.mulVec, dotProduct, fisher, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  calc
    _ = ∑ j, (c e * contrast (g.src e) (g.dst e) i) *
        (y j * contrast (g.src e) (g.dst e) j) := by
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [← Finset.mul_sum,← dotProduct,contrast_dot]; rfl

omit [Nonempty I] in
lemma fisher_bilin (g : EdgeFamily E I) (c : E → ℝ) (z y : I → ℝ) :
    z ⬝ᵥ (fisher g c *ᵥ y) = form (direction g) c z y := by
  simp only [dotProduct, fisher_mv, Finset.mul_sum, form_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  calc
    _ = ∑ i, (c e * direction g e y) * (z i * contrast (g.src e) (g.dst e) i) := by
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [← Finset.mul_sum,← dotProduct,contrast_dot]
      change c e * (y (g.src e)-y (g.dst e))*(z (g.src e)-z (g.dst e)) = _
      change _ = c e * (z (g.src e)-z (g.dst e))*(y (g.src e)-y (g.dst e))
      ring

omit [Nonempty I] in
lemma fisher_zero (g : EdgeFamily E I) (c : E → ℝ) (hc : ∀ e, 0 < c e)
    (z : I → ℝ) (hz : z ⬝ᵥ (fisher g c *ᵥ z) = 0) : ∀ i j, z i = z j := by
  apply g.separates z
  intro e
  rw [fisher_bilin,form_apply] at hz
  have H := Finset.single_le_sum (f:=fun k => c k * direction g k z * direction g k z)
    (fun k _ => by
      change 0 ≤ c k * direction g k z * direction g k z
      rw [mul_assoc, ← sq]
      exact mul_nonneg (hc k).le (sq_nonneg _))
    (Finset.mem_univ e)
  change c e * direction g e z * direction g e z ≤ _ at H
  rw [hz,mul_assoc, ← sq] at H
  by_contra! h
  have hN : direction g e z ≠ 0 := sub_ne_zero.mpr h
  exact (not_lt_of_ge H) (mul_pos (hc e) (sq_pos_of_ne_zero hN))

lemma solves_contrast (g : EdgeFamily E I) (c : E → ℝ) (hc : ∀ e, 0 < c e) (i j : I) :
    ∃ y, Solves (direction g) (contrastForm i j) c y := by
  let M := fisher g c
  have hpos (z : I → ℝ) : 0 ≤ z ⬝ᵥ (M *ᵥ z) := by
    rw [fisher_bilin]; exact form_nonneg _ (fun k => (hc k).le) z
  have hin := shift_invertible M (fisher_zero g c hc) hpos
  let y := (M+averaging)⁻¹ *ᵥ contrast i j
  have hY : M *ᵥ y = contrast i j := shift_inv_contrast_solves M (fisher_row g c) hin (fisher_symm g c) i j
  refine ⟨y, fun z => ?_⟩
  rw [form_symm, ← fisher_bilin, hY, contrast_dot]
  rfl

noncomputable def traceRisk (g : EdgeFamily E I) (c : E → ℝ) : ℝ :=
  (centeredInverse (fisher g c)).trace

lemma traceRisk_eq (g : EdgeFamily E I) (c : E → ℝ) (hc : ∀ e, 0 < c e) :
    traceRisk g c = (∑ i : I, ∑ j : I, value (direction g) (contrastForm i j) c) /
      (2*(Fintype.card I : ℝ)) := by
  unfold traceRisk
  rw [trace_eq_resistance _ (fisher_row g c) (fisher_symm g c)
    (fun z => by rw [fisher_bilin]; exact form_nonneg _ (fun k => (hc k).le) z)
    (fisher_zero g c hc)]
  simp only [value,fisher_bilin]
  rfl


lemma value_antitone (g : EdgeFamily E I) {c d : E → ℝ}
    (hc : ∀ e, 0 < c e) (hd : ∀ e, 0 < d e) (hcd : ∀ e, c e ≤ d e) (i j : I) :
    value (direction g) (contrastForm i j) d ≤ value (direction g) (contrastForm i j) c := by
  obtain ⟨y,hy⟩ := solves_contrast g c hc i j
  obtain ⟨z,hz⟩ := solves_contrast g d hd i j
  obtain ⟨f, hf, he, _⟩ := value_min_flow _ _ _ hc y hy
  obtain ⟨_,_,_,H⟩ := value_min_flow _ _ _ hd z hz
  apply le_trans (H f hf)
  rw [← he]
  exact Finset.sum_le_sum fun e _ => div_le_div_of_nonneg_left (sq_nonneg _) (hc e) (hcd e)

lemma trace_antitone (g : EdgeFamily E I) {c d : E → ℝ}
    (hc : ∀ e, 0 < c e) (hd : ∀ e, 0 < d e) (hcd : ∀ e, c e ≤ d e) :
    traceRisk g d ≤ traceRisk g c := by
  rw [traceRisk_eq g c hc,traceRisk_eq g d hd]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => value_antitone g hc hd hcd i j) (by positivity)

lemma trace_scale (g : EdgeFamily E I) {c : E → ℝ} (hc : ∀ e, 0 < c e)
    (r : ℝ) (hr : 0 < r) : traceRisk g (fun e => r*c e) = (1/r)*traceRisk g c := by
  rw [traceRisk_eq g c hc,traceRisk_eq g _ (fun e => mul_pos hr (hc e))]
  have H (i j : I) : value (direction g) (contrastForm i j) (fun e => r*c e) =
      (1/r)*value (direction g) (contrastForm i j) c := by
    obtain ⟨y, hy⟩ := solves_contrast g c hc i j
    exact value_scale _ _ _ hc r hr y hy
  simp_rw [H, ← Finset.mul_sum, mul_div_assoc]

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [Nonempty I] in
lemma measurable_det (A : Ω → Matrix I I ℝ)
    (hA : ∀ i j, Measurable (fun ω => A ω i j)) : Measurable (fun ω => (A ω).det) := by
  simp_rw [Matrix.det_apply']
  apply Finset.measurable_sum
  intro σ _
  apply Measurable.const_mul
  exact Finset.measurable_prod _ (fun i _ => hA _ _)

omit [Nonempty I] in
lemma centered_entry_measurable (g : EdgeFamily E I) (c : Ω → E → ℝ)
    (hm : ∀ e, Measurable (fun ω => c ω e)) (i j : I) :
    Measurable (fun ω => centeredInverse (fisher g (c ω)) i j) := by
  let A (ω : Ω) := fisher g (c ω)+averaging
  have HA (a b : I) : Measurable (fun ω => A ω a b) := by
    apply Measurable.add_const
    exact Finset.measurable_sum _ (fun e _ => ((hm e).mul_const _).mul_const _)
  have HB : Measurable (fun ω => (A ω).adjugate i j) := by
    simp_rw [Matrix.adjugate_apply]
    apply measurable_det
    intro k l
    by_cases h : k=j
    · subst k
      simp only [Matrix.updateRow_self]
      exact measurable_const
    · simp only [Matrix.updateRow_ne h]
      exact HA k l
  change Measurable (fun ω => ((A ω)⁻¹ : Matrix I I ℝ) i j - (averaging : Matrix I I ℝ) i j)
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact (((measurable_det A HA).inv).mul HB).sub_const _

lemma contrast_value_measurable (g : EdgeFamily E I) (c : Ω → E → ℝ)
    (hc : ∀ ω e, 0 < c ω e) (hm : ∀ e, Measurable (fun ω => c ω e)) (i j : I) :
    Measurable (fun ω => value (direction g) (contrastForm i j) (c ω)) := by
  have H (ω : Ω) :
      value (direction g) (contrastForm i j) (c ω) =
      centeredInverse (fisher g (c ω)) i i + centeredInverse (fisher g (c ω)) j j -
      centeredInverse (fisher g (c ω)) i j - centeredInverse (fisher g (c ω)) j i := by
    have Q := resistance_eq_centeredInverse (fisher g (c ω)) (fisher_row g _) (fisher_symm g _)
      (fun z => by rw [fisher_bilin]; exact form_nonneg _ (fun e => (hc ω e).le) z)
      (fisher_zero g _ (hc ω)) i j
    simp_rw [fisher_bilin] at Q
    exact Q
  simp_rw [H]
  exact (((centered_entry_measurable g c hm i i).add (centered_entry_measurable g c hm j j)).sub
    (centered_entry_measurable g c hm i j)).sub (centered_entry_measurable g c hm j i)

noncomputable def expectedTrace (g : EdgeFamily E I) (c : Ω → E → ℝ) : ℝ :=
  ∫ ω, traceRisk g (c ω) ∂μ

theorem expected_trace_sandwich (g : EdgeFamily E I)
    (c : Ω → E → ℝ) (hc : ∀ ω e, 0 < c ω e)
    (hm : ∀ e, Measurable (fun ω => c ω e))
    (AI : ∀ e, Integrable (fun ω => c ω e) μ)
    (HI : ∀ e, Integrable (fun ω => 1/c ω e) μ) :
    Integrable (fun ω => traceRisk g (c ω)) μ ∧
      traceRisk g (arith μ c) ≤ expectedTrace μ g c ∧
      expectedTrace μ g c ≤ traceRisk g (harm μ c) := by
  have hA (e : E) : 0 < arith μ c e := positive_integral μ (fun ω => hc ω e) (AI e)
  have hH (e : E) : 0 < harm μ c e := inv_pos.mpr
    (positive_integral μ (fun ω => one_div_pos.mpr (hc ω e)) (HI e))
  let R (i j : I) (ω : Ω) := value (direction g) (contrastForm i j) (c ω)
  have HE (i j : I) := expected_value_sandwich μ (direction g) (contrastForm i j) c hc AI HI
    (fun d hd => solves_contrast g d hd i j)
    (contrast_value_measurable g c hc hm i j)
  have RI (i j : I) : Integrable (R i j) μ := (HE i j).1
  have RI' (i : I) : Integrable (fun ω => ∑ j, R i j ω) μ :=
    integrable_finset_sum _ fun j _ => RI i j
  have FI : Integrable (fun ω => ∑ i, ∑ j, R i j ω) μ :=
    integrable_finset_sum _ fun i _ => RI' i
  have HT : expectedTrace μ g c = (∑ i, ∑ j, ∫ ω, R i j ω ∂μ)/(2*(Fintype.card I : ℝ)) := by
    unfold expectedTrace
    simp_rw [fun ω => traceRisk_eq g (c ω) (hc ω)]
    change (∫ ω, (∑ i, ∑ j, R i j ω)/(2*(Fintype.card I : ℝ)) ∂μ) = _
    rw [integral_div,integral_finset_sum _ (fun i _ => RI' i)]
    apply congrArg (fun z : ℝ => z / _)
    exact Finset.sum_congr rfl fun i _ => integral_finset_sum _ (fun j _ => RI i j)
  refine ⟨?_,?_,?_⟩
  · simp_rw [fun ω => traceRisk_eq g (c ω) (hc ω)]
    exact FI.div_const _
  · rw [HT, traceRisk_eq g _ hA]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => (HE i j).2.1) (by positivity)
  · rw [HT, traceRisk_eq g _ hH]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => (HE i j).2.2) (by positivity)

theorem harmonic_certificate (g : EdgeFamily E I)
    (c : Ω → E → ℝ) (hc : ∀ ω e, 0 < c ω e)
    (hm : ∀ e, Measurable (fun ω => c ω e))
    (AI : ∀ e, Integrable (fun ω => c ω e) μ)
    (HI : ∀ e, Integrable (fun ω => 1/c ω e) μ)
    (κ : ℝ) (hk : 0 < κ) (hρ : ∀ e, arith μ c e * (∫ ω, 1/c ω e ∂μ) ≤ κ) :
    traceRisk g (harm μ c) ≤ κ*expectedTrace μ g c := by
  have hA (e : E) : 0 < arith μ c e := positive_integral μ (fun ω => hc ω e) (AI e)
  have hH' (e : E) : 0 < ∫ ω, 1 / c ω e ∂μ :=
    positive_integral μ (fun ω => one_div_pos.mpr (hc ω e)) (HI e)
  have hH (e : E) : 0 < harm μ c e := inv_pos.mpr (hH' e)
  have H (e : E) : arith μ c e ≤ κ * harm μ c e := by
    rw [harm, ← div_eq_mul_inv]
    exact (le_div_iff₀ (hH' e)).mpr (hρ e)
  have h := trace_antitone g hA (fun e => mul_pos hk (hH e)) H
  rw [trace_scale g hH κ hk] at h
  have H' := mul_le_mul_of_nonneg_left h hk.le
  rw [← mul_assoc, one_div, mul_inv_cancel₀ hk.ne',one_mul] at H' 
  exact H'.trans (mul_le_mul_of_nonneg_left (expected_trace_sandwich μ g c hc hm AI HI).2.1 hk.le)

#print axioms expected_trace_sandwich
#print axioms harmonic_certificate

end ConstructiveA
