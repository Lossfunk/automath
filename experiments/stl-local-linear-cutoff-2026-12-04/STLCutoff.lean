import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace STLCutoff

variable {ι : Type*}

def mean (s : Finset ι) (w x : ι → ℝ) : ℝ := ∑ i ∈ s, w i * x i

def variance (s : Finset ι) (w x : ι → ℝ) : ℝ :=
  ∑ i ∈ s, w i * (x i - mean s w x)^2

theorem variance_width (s : Finset ι) (w x : ι → ℝ) (a b : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1)
    (hx : ∀ i ∈ s, a ≤ x i ∧ x i ≤ b) :
    4 * variance s w x ≤ (b-a)^2 := by
  let m := mean s w x
  have eqn : ∑ i ∈ s, w i * ((x i - m)^2 + (x i-a)*(b-x i)) =
      (a+b-2*m)*m + (m^2-a*b) := by
    calc
      _ = ∑ i ∈ s, ((a+b-2*m)*(w i*x i) + (m^2-a*b)*w i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, mul_one]; rfl
  rw [Finset.sum_congr rfl (fun i _ => mul_add (w i) _ _), Finset.sum_add_distrib] at eqn
  have hp : 0 ≤ ∑ i ∈ s, w i * ((x i-a)*(b-x i)) :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi)
      (mul_nonneg (sub_nonneg.mpr (hx i hi).1) (sub_nonneg.mpr (hx i hi).2)))
  change 4 * (∑ i ∈ s, w i * (x i - m)^2) ≤ (b-a)^2
  nlinarith [sq_nonneg (2*m-a-b)]

theorem cutoff_no_line (s : Finset ι) (w x : ι → ℝ) (a b cap : ℝ)
    (hab : a ≤ b) (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1)
    (hx : ∀ i ∈ s, a ≤ x i ∧ x i ≤ b)
    (hcap : b-a ≤ 2*cap) :
    ¬ cap^2 < variance s w x := by
  have h := variance_width s w x a b hw h1 hx
  have g := mul_nonneg (sub_nonneg.mpr hcap) (show 0 ≤ 2*cap + (b-a) by linarith)
  nlinarith

-- Span three, left endpoint xs=1, two nonzero tricube weights: 1 and 343/512.
-- Weighted variance and mean are independent of the padded length.
theorem span_three_padding :
    let w : ℝ := (343/512) / (1+343/512)
    let v := w * (1-w)
    ((3-1 : ℝ)/1000)^2 < v ∧
    ¬ ((2001-1 : ℝ)/1000)^2 < v ∧
    1 + w = 1 + (343 : ℝ)/855 ∧
    1 < 1 + w := by norm_num

-- Linear correction at the left endpoint recovers the affine response exactly.
theorem span_three_affine_line :
    let w : ℝ := (343/512) / (1+343/512)
    let v := w * (1-w)
    ((1-w)*(1 + (-w)/v*(-w)))*1 + (w*(1 + (-w)/v*(1-w)))*2 = 1 := by
  norm_num

-- In exact arithmetic, a centered window needs no line correction.
theorem correction_zero_at_center (x m c : ℝ) (h : x = m) :
    (x-m)/c = 0 := by simp [h]

-- In a nondegenerate window an affine response is reproduced at the
-- evaluation point; the constant fit returns the response at the weight center.
theorem affine_center_and_line (s : Finset ι) (w x : ι → ℝ)
    (h1 : ∑ i ∈ s, w i = 1) (target intercept slope : ℝ)
    (hv : variance s w x ≠ 0) :
    (∑ i ∈ s, w i * (intercept + slope*x i)) =
      intercept + slope * mean s w x ∧
    (∑ i ∈ s, w i * (1 + (target - mean s w x) / variance s w x *
        (x i - mean s w x)) * (intercept + slope*x i)) =
      intercept + slope * target := by
  let m := mean s w x
  let v := variance s w x
  have ha : (∑ i ∈ s, w i * (intercept + slope*x i)) = intercept + slope*m := by
    calc
    _ = ∑ i ∈ s, (intercept * w i + slope * (w i*x i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, mul_one]; rfl
  have hc : ∑ i ∈ s, w i * (x i-m) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_comm _ m, ← Finset.mul_sum, h1, mul_one]
    change m - m = 0
    exact sub_self m
  refine ⟨ha, ?_⟩
  change (∑ i ∈ s, w i * (1+(target-m)/v*(x i-m)) * (intercept+slope*x i)) = _
  calc
    _ = ∑ i ∈ s, (w i*(intercept+slope*x i) +
        ((target-m)/v*(intercept+slope*m)) * (w i*(x i-m)) +
        ((target-m)/v*slope) * (w i*(x i-m)^2)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ha,
        ← Finset.mul_sum, hc, mul_zero, add_zero, ← Finset.mul_sum]
      change intercept + slope*m + ((target-m)/v*slope)*v = _
      field_simp [show v ≠ 0 from hv]
      ring

#print axioms correction_zero_at_center
#print axioms affine_center_and_line
#print axioms variance_width
#print axioms cutoff_no_line
#print axioms span_three_padding
#print axioms span_three_affine_line
end STLCutoff
