import SharpGeometry

open GenContFract
open GenContFract (of)
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace FlintHills
open HarmonicSine

private theorem pole_proxy_upper_at_dist (s : ℝ) {t d : ℝ} (ht : 0<t) (x : ℝ)
    (hx : Irrational x) (r : ℚ) (hd : 0<d) (h : d≤|x-(r:ℝ)|) :
    sigmaByRational s t x r ≤ d^(-t) * (r.den:ℝ)^(-(s+t)) := by
  have hh := sigmaByRational_upper s ht x hx r
  unfold rationalPoleTerm at hh
  rw [sub_zero,max_eq_right (inv_nonneg.mpr (abs_nonneg _)),
    Real.inv_rpow (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _)] at hh
  have hr := Real.rpow_le_rpow_of_nonpos hd h (neg_nonpos.mpr ht.le)
  exact hh.trans (by simpa only [mul_comm] using
    mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg (Nat.cast_nonneg r.den) (-(s+t))))

noncomputable def sharpRegularBound (s t : ℝ) (q : ℝ) (N : ℕ) : ℝ :=
  2*(2:ℝ)^t*q^t*sinePrefixSimpleSum s N

theorem sharpRegularBound_nonneg (s t : ℝ) (q : ℝ) (hq : 0≤q) (N : ℕ) :
    0 ≤ sharpRegularBound s t q N := by
  unfold sharpRegularBound
  have := sinePrefixSimpleSum_nonneg s N
  positivity

/-- Bound all the other convergent terms near a reduced rational pole.
The denominator fibers cost at most two, not a factor of N. -/
theorem sigmaPrefix_sharp_local_upper (s : ℝ) {t : ℝ} (ht : 0<t) {N : ℕ} {a : ℚ}
    (ha : a∈prefixRationalPoles N) {x : ℝ} (hx : Irrational x)
    (hxd : 0 < |x-(a:ℝ)|) (hnear : |x-(a:ℝ)|≤fareyRadius N a.den) :
    sigmaPrefix s t N x ≤ (a.den:ℝ)^(-(s+t))*|x-(a:ℝ)|^(-t) +
      sharpRegularBound s t (a.den:ℝ) N := by
  classical
  let F (r : ℚ) := if r=a then 0 else sigmaByRational s t x r
  have hq : (0:ℝ)<a.den := by exact_mod_cast a.den_pos
  have hother (r : ℚ) (hr : r∈prefixRationalPoles N) :
      F r ≤ (2:ℝ)^t*(a.den:ℝ)^t*(r.den:ℝ)^(-s) := by
    unfold F
    split
    · positivity
    · rename_i hne
      have hrp : (0:ℝ)<r.den := by exact_mod_cast r.den_pos
      have hrN : (r.den:ℝ)≤N := by exact_mod_cast ((prefixRationalPoles_mem N r).1 hr).2
      have hsep := rational_pole_separation (Ne.symm hne)
      have hδ : fareyRadius N a.den ≤ 1/(4*(a.den:ℝ)*(r.den:ℝ)) := by
        unfold fareyRadius
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left hrN (by positivity))
      have htri : |(a:ℝ)-(r:ℝ)| ≤ |x-(a:ℝ)| + |x-(r:ℝ)| := by
        have h := abs_sub_le (a:ℝ) x (r:ℝ)
        rwa [abs_sub_comm (a:ℝ) x] at h
      have hdist : 1/(2*(a.den:ℝ)*(r.den:ℝ)) ≤ |x-(r:ℝ)| := by
        have hsm := hnear.trans hδ
        rw [show (1:ℝ)/(4*(a.den:ℝ)*(r.den:ℝ)) = (1/((a.den:ℝ)*(r.den:ℝ)))/4 by ring] at hsm
        rw [show (1:ℝ)/(2*(a.den:ℝ)*(r.den:ℝ)) = (1/((a.den:ℝ)*(r.den:ℝ)))/2 by ring]
        linarith [hsep.trans htri,show 0≤(1:ℝ)/((a.den:ℝ)*(r.den:ℝ)) by positivity]
      have h := pole_proxy_upper_at_dist s ht x hx r (by positivity) hdist
      rw [one_div,Real.inv_rpow (by positivity : 0≤2*(a.den:ℝ)*(r.den:ℝ)),
        Real.rpow_neg (by positivity : 0≤2*(a.den:ℝ)*(r.den:ℝ)),inv_inv,
        Real.mul_rpow (by positivity) hrp.le,Real.mul_rpow (by norm_num) hq.le,mul_assoc,
        ← Real.rpow_add hrp,show t+ -(s+t)= -s by ring] at h
      exact h
  have h := cf_quantitative_sum_bound x hx N F
    (fun q => (2:ℝ)^t*(a.den:ℝ)^t*(q:ℝ)^(-s))
    (fun q => by positivity) (fun r hr => by simp [F,sigmaByRational_zero s t x r hr]) hother
  rw [← Finset.mul_sum] at h
  have h₁ : (∑ r ∈ prefixRationalPoles N, F r) ≤ sharpRegularBound s t (a.den:ℝ) N := by
    simpa only [sharpRegularBound,sinePrefixSimpleSum,mul_assoc] using h
  have hsum : sigmaPrefix s t N x =
      sigmaByRational s t x a + ∑ r ∈ prefixRationalPoles N, F r := by
    unfold sigmaPrefix
    rw [← Finset.add_sum_erase _ _ ha]
    congr 1
    have hE : (∑ r ∈ (prefixRationalPoles N).erase a, F r) =
        ∑ r ∈ prefixRationalPoles N, F r := by
      apply Finset.sum_subset (Finset.erase_subset _ _)
      intro r hr hnr
      have he : r=a := by
        by_contra h
        exact hnr (Finset.mem_erase.mpr ⟨h,hr⟩)
      simp [F,he]
    rw [← hE]
    apply Finset.sum_congr rfl
    intro r hr
    exact (if_neg (Finset.mem_erase.mp hr).1).symm
  have hcen := pole_proxy_upper_at_dist s ht x hx a hxd le_rfl
  rw [hsum]
  exact add_le_add (by simpa only [mul_comm] using hcen) h₁


theorem sigmaPrefix_sharp_off_grid_bound (s : ℝ) {t : ℝ} (ht : 0<t) {N : ℕ} (hN : 0<N)
    {x : ℝ} (hx : Irrational x)
    (hfar : ∀ a ∈ prefixRationalPoles N, fareyRadius N a.den ≤ |x-(a:ℝ)|) :
    sigmaPrefix s t N x ≤ 2*(4*(N:ℝ))^t * sinePrefixSimpleSum s N := by
  unfold sigmaPrefix
  have h := cf_quantitative_sum_bound x hx N (sigmaByRational s t x)
    (fun q => (4*(N:ℝ))^t*(q:ℝ)^(-s))
    (fun q => by positivity)
    (fun r h => sigmaByRational_zero s t x r h) (by
      intro r hr
      have hq : (0:ℝ)<r.den := by exact_mod_cast r.den_pos
      have hd : 0<fareyRadius N r.den := fareyRadius_pos hN hq
      have hh := pole_proxy_upper_at_dist s ht x hx r hd (hfar _ hr)
      have hR : fareyRadius N r.den = ((4*(N:ℝ))*(r.den:ℝ))⁻¹ := by
        unfold fareyRadius
        ring
      rw [hR,Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),inv_inv,
        Real.mul_rpow (by positivity) hq.le,mul_assoc,← Real.rpow_add hq,
        show t+ -(s+t)= -s by ring] at hh
      exact hh)
  rw [← Finset.mul_sum] at h
  simpa only [sinePrefixSimpleSum,mul_assoc] using h

#print axioms sigmaPrefix_sharp_local_upper
#print axioms sigmaPrefix_sharp_off_grid_bound
end FlintHills
