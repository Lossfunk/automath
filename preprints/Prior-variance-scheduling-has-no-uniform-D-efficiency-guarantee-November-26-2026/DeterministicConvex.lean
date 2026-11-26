import GaussianHarmonicDesign

namespace ConstructiveA
open ExpectedThomson CenteredTrace
open scoped BigOperators NNReal

variable {E I : Type*} [Fintype E] [Fintype I] [DecidableEq I] [Nonempty I]

lemma contrast_value_mix_le (g : EdgeFamily E I) (c d : E → ℝ)
    (hc : ∀ e, 0 < c e) (hd : ∀ e, 0 < d e)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (i j : I) :
    value (direction g) (contrastForm i j) (fun e => t*c e + (1-t)*d e) ≤
     t*value (direction g) (contrastForm i j) c + (1-t)*value (direction g) (contrastForm i j) d := by
  let L := contrastForm i j
  let a := direction g
  let b := fun e => t*c e + (1-t)*d e
  have hb (e : E) : 0 < b e := by
    have H : t=0 ∨ 0<t := ht.eq_or_lt.imp Eq.symm id
    rcases H with h | h
    · simp [b,h,hd e]
    · exact add_pos_of_pos_of_nonneg (mul_pos h (hc e)) (mul_nonneg (sub_nonneg.mpr ht') (hd e).le)
  obtain ⟨y,hy⟩ := solves_contrast g b hb i j
  obtain ⟨yc,hyc⟩ := solves_contrast g c hc i j
  obtain ⟨yd,hyd⟩ := solves_contrast g d hd i j
  have H := add_le_add
    (mul_le_mul_of_nonneg_left (dual_bound a L c hc yc hyc y) ht)
    (mul_le_mul_of_nonneg_left (dual_bound a L d hd yd hyd y) (sub_nonneg.mpr ht'))
  have F : form a b y y = t*form a c y y + (1-t)*form a d y y := by
    simp only [form_apply,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    dsimp [b]
    ring
  change value a L b ≤ _
  rw [value_eq_L _ _ _ hb y hy]
  have HH := hy y
  change form a b y y = L y at HH
  rw [F] at HH
  linarith only [H,HH]

/-- Convexity inequality for the deterministic centered inverse trace on
strictly positive coefficients of a fixed connected support. -/
theorem trace_mix_le (g : EdgeFamily E I) (c d : E → ℝ)
    (hc : ∀ e, 0 < c e) (hd : ∀ e, 0 < d e)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    traceRisk g (fun e => t*c e+(1-t)*d e) ≤ t*traceRisk g c+(1-t)*traceRisk g d := by
  have hb (e : E) : 0 < t*c e+(1-t)*d e := by
    rcases lt_or_eq_of_le ht with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos h (hc e)) (mul_nonneg (sub_nonneg.mpr ht') (hd e).le)
    · simp [← h,hd e]
  rw [traceRisk_eq g _ hb,traceRisk_eq g c hc,traceRisk_eq g d hd]
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => contrast_value_mix_le g c d hc hd t ht ht' i j

#print axioms trace_mix_le
end ConstructiveA
