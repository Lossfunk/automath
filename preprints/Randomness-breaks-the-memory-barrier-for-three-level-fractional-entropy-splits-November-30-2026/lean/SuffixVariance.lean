import Scalar

namespace FractionalSplits.Randomized
open Real
open scoped BigOperators
noncomputable section

/-- The squared secant of p sqrt(log(1/p)) is controlled by one
logarithmic endpoint and one reciprocal endpoint. No tangent or heavy-label
correction is needed for a second-moment bound at exponent one half. -/
theorem sqrt_score_squared_secant (p q : ℝ)
    (hq : 0 ≤ q) (hqp : q < p) (hp : p ≤ 1) :
    (score (1/2) p - score (1/2) q)^2 ≤
      (p - q)^2 * (log (1/p) + 1/(1-q)) := by
  have hp0 : 0 < p := hq.trans_lt hqp
  have hq1 : q < 1 := hqp.trans_le hp
  have hLp : 0 ≤ log (1/p) := Real.log_nonneg ((le_div_iff₀ hp0).2 (by linarith))
  have hz : 0 < 1-q := sub_pos.mpr hq1
  by_cases hy : q = 0
  · subst q
    simp only [score, zero_mul, sub_zero]
    rw [← Real.sqrt_eq_rpow, mul_pow, Real.sq_sqrt hLp]
    have hu : 0 ≤ 1/(1-(0:ℝ)) := by positivity
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1/1)) (sq_nonneg p)
  · have hq0 : 0 < q := lt_of_le_of_ne hq (Ne.symm hy)
    have hLq : 0 < log (1/q) := Real.log_pos ((lt_div_iff₀ hq0).2 (by linarith))
    have hL := log_inverse_mono hq0 hqp.le
    have hdiff : log (1/q) - log (1/p) = log (p/q) := by
      rw [Real.log_div one_ne_zero hy, Real.log_div one_ne_zero hp0.ne',
        Real.log_div hp0.ne' hy, Real.log_one]
      ring
    have hlog : q * (log (1/q) - log (1/p)) ≤ p-q := by
      rw [hdiff]
      have hc := Real.log_le_sub_one_of_pos (div_pos hp0 hq0)
      calc
        _ ≤ q * (p/q-1) := mul_le_mul_of_nonneg_left hc hq
        _ = p-q := by field_simp
    have hsmall : 1-q ≤ log (1/q) := by
      have ht := Real.log_le_sub_one_of_pos hq0
      rw [Real.log_div one_ne_zero hy, Real.log_one]
      linarith
    have hC := (chord_bound (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1/2:ℝ) ≤ 1 by norm_num) hLq (sub_nonneg.mpr hL)
      (by linarith : log (1/q) - log (1/p) ≤ log (1/q))).2
    rw [sub_sub_cancel, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hC
    have sexp : (1/2:ℝ)-1 = -(1/2) := by norm_num
    rw [sexp, Real.rpow_neg hLq.le, ← Real.sqrt_eq_rpow] at hC
    let A := (p-q) * Real.sqrt (log (1/p))
    let B := q * (Real.sqrt (log (1/q)) - Real.sqrt (log (1/p)))
    have hA : 0 ≤ A := mul_nonneg (sub_nonneg.mpr hqp.le) (Real.sqrt_nonneg _)
    have hB : 0 ≤ B := mul_nonneg hq (sub_nonneg.mpr (Real.sqrt_le_sqrt hL))
    have hB' : B ≤ (p-q) / Real.sqrt (log (1/q)) := by
      have hh := mul_le_mul_of_nonneg_left hC hq
      refine hh.trans ?_
      rw [← mul_assoc, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hlog (by positivity)
    have hBs : B^2 ≤ (p-q)^2/(1-q) := by
      calc
        _ ≤ ((p-q)/Real.sqrt (log (1/q)))^2 := by gcongr
        _ = (p-q)^2 / log (1/q) := by rw [div_pow, Real.sq_sqrt hLq.le]
        _ ≤ _ := by gcongr
    have hAs : A^2 = (p-q)^2 * log (1/p) := by
      dsimp [A]
      rw [mul_pow, Real.sq_sqrt hLp]
    have hex : score (1/2) p - score (1/2) q = A-B := by
      simp only [score, ← Real.sqrt_eq_rpow, A, B]
      ring
    rw [hex]
    calc
      _ ≤ A^2+B^2 := by nlinarith only [mul_nonneg hA hB]
      _ ≤ _ := by rw [hAs]; linarith only [hBs, show (p-q)^2 * (log (1/p)+1/(1-q)) = (p-q)^2 * log (1/p)+(p-q)^2/(1-q) from by ring]

theorem suffix_expectation {I : Type*} [Fintype I]
    (f : I → ℕ) (h : ℝ → ℝ) (h0 : h 0 = 0) (m : ℝ) :
    (∑ i, ∑ r ∈ Finset.range (f i), (h ((r+1:ℕ)/m) - h (r/m))) =
      ∑ i, h (f i/m) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_range_sub (fun r : ℕ => h (r/m))]
  simp [h0]

#print axioms sqrt_score_squared_secant
#print axioms suffix_expectation
end
end FractionalSplits.Randomized
