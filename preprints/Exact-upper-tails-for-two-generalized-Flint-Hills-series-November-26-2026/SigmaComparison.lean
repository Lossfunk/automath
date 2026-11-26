import SigmaProxy

open GenContFract
open GenContFract (of)
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace FlintHills
open HarmonicSine

/-- One term of Dan's denominator series, using any real's CF denominators. -/
noncomputable def sigmaTerm (s t x : ℝ) (n : ℕ) : ℝ :=
  ((of x).dens n)^(-s) * ((of x).dens (n+1))^t

noncomputable def sigmaByRational (s t x : ℝ) (r : ℚ) : ℝ := by
  classical
  exact if h : ∃ n, x.convergent n = r then sigmaTerm s t x (Nat.find h) else 0

theorem sigmaTerm_nonneg (s t x : ℝ) (n : ℕ) : 0 ≤ sigmaTerm s t x n :=
  mul_nonneg (Real.rpow_nonneg zero_le_of_den _) (Real.rpow_nonneg zero_le_of_den _)

theorem sigmaByRational_nonneg (s t x : ℝ) (r : ℚ) : 0 ≤ sigmaByRational s t x r := by
  unfold sigmaByRational
  split
  · exact sigmaTerm_nonneg _ _ _ _
  · exact le_rfl

theorem sigmaByRational_convergent (s t x : ℝ) (hx : Irrational x) (n : ℕ) :
    sigmaByRational s t x (x.convergent n) = sigmaTerm s t x n := by
  classical
  have h : ∃ j, x.convergent j = x.convergent n := ⟨n,rfl⟩
  rw [sigmaByRational,dif_pos h, cf_convergent_injective x hx (Nat.find_spec h)]

theorem sigmaByRational_zero (s t x : ℝ) (r : ℚ) (h : ¬∃ n, x.convergent n = r) :
    sigmaByRational s t x r = 0 := by
  classical
  rw [sigmaByRational,dif_neg h]

private theorem sigmaTerm_factor (s t x : ℝ) (hx : Irrational x) (n : ℕ) (r : ℚ)
    (hr : x.convergent n = r) :
    sigmaTerm s t x n = (r.den:ℝ)^(-(s+t)) *
      ((r.den:ℝ)*(of x).dens (n+1))^t := by
  have hq : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have hden := (conts_eq_reduced_convergent x hx n).2
  rw [hr] at hden
  rw [sigmaTerm,hden, Real.mul_rpow hq.le zero_le_of_den, ← mul_assoc, ← Real.rpow_add hq,
    show -(s+t)+t = -s by ring]

theorem sigmaByRational_upper (s : ℝ) {t : ℝ} (ht : 0<t) (x : ℝ) (hx : Irrational x)
    (r : ℚ) : sigmaByRational s t x r ≤ rationalPoleTerm s t r 0 x := by
  classical
  unfold sigmaByRational
  split
  · rename_i h
    let j := Nat.find h
    have hc : x.convergent j = r := Nat.find_spec h
    have hq : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
    have hqn : 0 < (of x).dens (j+1) := zero_lt_one.trans_le (of_den_one_le x hx _)
    have hden := (conts_eq_reduced_convergent x hx j).2
    rw [hc] at hden
    have hxd := abs_pos.mpr (sub_ne_zero.mpr (fun he : x = (r:ℝ) => hx ⟨r,he.symm⟩))
    have hu := cf_error_upper x hx j
    rw [real_cf_error_as_distance x hx j, hc, hden] at hu
    have h' := (le_div_iff₀ hqn).mp hu
    have hh : (r.den:ℝ)*(of x).dens (j+1) ≤ |x-(r:ℝ)|⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ hxd).mpr
      linarith only [h', show (r.den:ℝ)*(of x).dens (j+1)*|x-(r:ℝ)|=
        (r.den:ℝ)*|x-(r:ℝ)| * (of x).dens (j+1) by ring]
    rw [sigmaTerm_factor s t x hx j r hc, rationalPoleTerm, sub_zero]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_nonneg hq.le hqn.le) (hh.trans (le_max_right _ _)) ht.le)
      (Real.rpow_nonneg hq.le _)
  · exact rationalPoleTerm_nonneg _ _ _ _ _

noncomputable def lowerCutoff (r : ℚ) : ℝ := 2 * (r.den:ℝ)^2

theorem sigmaByRational_lower (s : ℝ) {t : ℝ} (ht : 0<t) (x : ℝ) (hx : Irrational x)
    (r : ℚ) : rationalPoleTerm s t r (lowerCutoff r) x ≤ sigmaByRational s t x r := by
  classical
  have hq : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have hxd := abs_pos.mpr (sub_ne_zero.mpr (fun he : x = (r:ℝ) => hx ⟨r,he.symm⟩))
  unfold sigmaByRational
  split
  · rename_i h
    let j := Nat.find h
    have hc : x.convergent j = r := Nat.find_spec h
    have hqn : 0 < (of x).dens (j+1) := zero_lt_one.trans_le (of_den_one_le x hx _)
    have hden := (conts_eq_reduced_convergent x hx j).2
    rw [hc] at hden
    have hl := cf_error_sharp_lower x hx j
    rw [real_cf_error_as_distance x hx j,hc,hden] at hl
    have hh : |x-(r:ℝ)|⁻¹-lowerCutoff r ≤ (r.den:ℝ)*(of x).dens (j+1) := by
      rw [← one_div, sub_le_iff_le_add, div_le_iff₀ hxd, lowerCutoff]
      linarith only [hl, show ((r.den:ℝ)*(of x).dens (j+1) + 2*(r.den:ℝ)^2)*|x-(r:ℝ)| =
        (of x).dens (j+1) * ((r.den:ℝ)*|x-(r:ℝ)|) + 2*(r.den:ℝ)*((r.den:ℝ)*|x-(r:ℝ)|) by ring]
    rw [sigmaTerm_factor s t x hx j r hc, rationalPoleTerm]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_max_left _ _) (max_le (mul_nonneg hq.le hqn.le) hh) ht.le)
      (Real.rpow_nonneg hq.le _)
  · rename_i h
    have hh : |x-(r:ℝ)|⁻¹ ≤ lowerCutoff r := by
      by_contra! habs
      have hh' : |x-(r:ℝ)| < 1 / (2*(r.den:ℝ)^2) := by
        change 2*(r.den:ℝ)^2 < |x-(r:ℝ)|⁻¹ at habs
        rw [← one_div, lt_div_iff₀ hxd, mul_comm, ← lt_div_iff₀ (by positivity)] at habs
        exact habs
      obtain ⟨j,hj⟩ := Real.exists_convs_eq_rat hh'
      rw [Real.convs_eq_convergent] at hj
      exact h ⟨j, Rat.cast_injective hj⟩
    unfold rationalPoleTerm
    rw [max_eq_left (sub_nonpos.mpr hh),Real.zero_rpow ht.ne',mul_zero]

noncomputable def sigmaFull (s t x : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (sigmaTerm s t x n)

theorem sigmaFull_eq_rational (s t x : ℝ) (hx : Irrational x) :
    sigmaFull s t x = ∑' r : ℚ, ENNReal.ofReal (sigmaByRational s t x r) := by
  classical
  let e := Equiv.ofInjective x.convergent (cf_convergent_injective x hx)
  let f (r : ℚ) : ℝ≥0∞ := ENNReal.ofReal (sigmaByRational s t x r)
  have hF : (Set.range x.convergent).indicator f = f := by
    funext r
    by_cases h : r∈Set.range x.convergent
    · exact Set.indicator_of_mem h _
    · rw [Set.indicator_of_not_mem h]
      dsimp [f]
      rw [sigmaByRational_zero s t x r h,ENNReal.ofReal_zero]
  unfold sigmaFull
  calc
    _ = ∑' n : ℕ, f ((e n).val) := tsum_congr fun n => by
      dsimp [e,f]
      rw [sigmaByRational_convergent s t x hx n]
    _ = ∑' r : ↥(Set.range x.convergent), f r.val := e.tsum_eq (f ∘ Subtype.val)
    _ = _ := by rw [tsum_subtype (Set.range x.convergent) f,hF]

#print axioms sigmaByRational_upper
#print axioms sigmaByRational_lower
#print axioms sigmaFull_eq_rational
end FlintHills
