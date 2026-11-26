import RateGeometry
import Mathlib.Data.Real.Pi.Bounds

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace FlintHills

private theorem sineTerm_upper_from_distance (s : ℝ) {t D : ℝ} (ht : 0<t)
    (n : ℕ) (hn : 0<n) (x : ℝ) (hD : 0<D)
    (h : (n:ℝ)*D ≤ nearestIntDistance ((n:ℝ)*x)) :
    sineTerm s t n x ≤ (2*D)^(-t) * (n:ℝ)^(-(s+t)) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hl := two_mul_dist_le_abs_sine ((n:ℝ)*x)
  have hh : (n:ℝ)*(2*D) ≤ |Real.sin (Real.pi*((n:ℝ)*x))| := by linarith
  have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos hnR (mul_pos (by norm_num) hD)) hh (neg_nonpos.mpr ht.le)
  unfold sineTerm
  calc
    _ ≤ (n:ℝ)^(-s) * ((n:ℝ)*(2*D))^(-t) :=
      mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hnR.le _)
    _ = _ := by
      rw [Real.mul_rpow hnR.le (by positivity), show -(s+t)= -s + -t by ring, Real.rpow_add hnR]
      ring

/-- A quantitative bound off the rational pole neighborhoods. -/
theorem sinePrefix_off_grid_bound (s : ℝ) {t : ℝ} (ht : 0<t) {N : ℕ} (hN : 0<N)
    {x : ℝ} (hx : x∈Icc (0:ℝ) 1)
    (hfar : ∀ a ∈ prefixPoles N, gridGap N ≤ |x-a|) :
    sinePrefix s t N x ≤ (2*gridGap N)^(-t) *
      ∑ k ∈ Finset.range N, (((k+1:ℕ):ℝ)^(-(s+t))) := by
  unfold sinePrefix
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  have hkn : k+1≤N := by have := Finset.mem_range.mp hk; omega
  obtain ⟨r,hr,_,hD,_⟩ := nearest_grid_rational (Nat.succ_pos k) hkn hx
  have hcast : (r:ℝ)∈prefixPoles N := by
    rw [← prefixRationalPoles_cast N]
    exact Finset.mem_map.mpr ⟨r,hr,rfl⟩
  apply sineTerm_upper_from_distance s ht _ (Nat.succ_pos k) _ (gridGap_pos hN)
  rw [hD]
  exact mul_le_mul_of_nonneg_left (hfar _ hcast) (by positivity)

/-- Around a rational center, a term for which the center is not a pole
stays uniformly bounded by q^t n^{-s}. -/
theorem sineTerm_regular_bound (s : ℝ) {t : ℝ} (ht : 0<t) {N n : ℕ}
    (hn : 0<n) (hnN : n≤N) (r : ℚ) (hr : r∈prefixRationalPoles N)
    {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (hnear : |x-(r:ℝ)| ≤ gridGap N)
    (hreg : Real.sin (Real.pi*((n:ℝ)*(r:ℝ))) ≠ 0) :
    sineTerm s t n x ≤ (r.den:ℝ)^t * (n:ℝ)^(-s) := by
  obtain ⟨a,_,haD,hD,ha0⟩ := nearest_grid_rational hn hnN hx
  have hne : r≠a := fun h => hreg (h.symm ▸ ha0)
  have hq : (0:ℝ)<r.den := by exact_mod_cast r.den_pos
  have han : (a.den:ℝ)≤n := by exact_mod_cast haD
  have hqn : (r.den:ℝ)≤N := by exact_mod_cast ((prefixRationalPoles_mem N r).1 hr).2
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hnN' : (n:ℝ)≤N := by exact_mod_cast hnN
  have hs : 1/((r.den:ℝ)*(n:ℝ)) ≤ |(r:ℝ)-(a:ℝ)| :=
    (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left han hq.le)).trans
      (rational_pole_separation hne)
  have hΔ : gridGap N ≤ 1/(4*(r.den:ℝ)*(n:ℝ)) := by
    unfold gridGap
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_two]
    nlinarith [mul_le_mul hqn hnN' hnR.le (show (0:ℝ)≤N by positivity)]
  have htri : |(r:ℝ)-(a:ℝ)| ≤ |x-(r:ℝ)| + |x-(a:ℝ)| := by
    have h := abs_sub_le (r:ℝ) x (a:ℝ)
    rwa [abs_sub_comm (r:ℝ) x] at h
  have hnear' : (n:ℝ)*|x-(r:ℝ)| ≤ (1:ℝ)/(4*(r.den:ℝ)) := by
    have h := mul_le_mul_of_nonneg_left (hnear.trans hΔ) hnR.le
    have he : (n:ℝ)*(1/(4*(r.den:ℝ)*(n:ℝ))) = 1/(4*(r.den:ℝ)) := by field_simp; ring
    rwa [he] at h
  have hsep' : 1/(r.den:ℝ) ≤ (n:ℝ)*|x-(r:ℝ)|+(n:ℝ)*|x-(a:ℝ)| := by
    have h := mul_le_mul_of_nonneg_left (hs.trans htri) hnR.le
    have he : (n:ℝ)*(1/((r.den:ℝ)*(n:ℝ))) = 1/(r.den:ℝ) := by field_simp; ring
    rwa [he,mul_add] at h
  have hsine := two_mul_dist_le_abs_sine ((n:ℝ)*x)
  rw [hD] at hsine
  have hh : 1/(r.den:ℝ) ≤ |Real.sin (Real.pi*((n:ℝ)*x))| := by
    linarith [show 1/(4*(r.den:ℝ)) = (1/(r.den:ℝ))/4 by ring,
      one_div_nonneg.mpr hq.le]
  have he := Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr hq) hh (neg_nonpos.mpr ht.le)
  unfold sineTerm
  have he' : |Real.sin (Real.pi*((n:ℝ)*x))|^(-t) ≤ (r.den:ℝ)^t := by
    rw [one_div,Real.inv_rpow hq.le,Real.rpow_neg hq.le,inv_inv] at he
    exact he
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left he' (Real.rpow_nonneg hnR.le (-s))

theorem sine_at_integer_phase (n : ℕ) {a x : ℝ}
    (ha : Real.sin (Real.pi*((n:ℝ)*a))=0) :
    |Real.sin (Real.pi*((n:ℝ)*x))| = |Real.sin (Real.pi*((n:ℝ)*(x-a)))| := by
  obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp ha
  have he : Real.pi*((n:ℝ)*x) = Real.pi*((n:ℝ)*(x-a)) + (m:ℝ)*Real.pi := by
    rw [hm]
    ring
  rw [he,Real.sin_add_int_mul_pi,abs_mul,← Real.norm_eq_abs,norm_zpow,
    norm_neg,norm_one,one_zpow,one_mul]

theorem sineTerm_singular_bounds (s : ℝ) {t : ℝ} (ht : 0<t) {N n : ℕ}
    (hn : 0<n) (hnN : n≤N) {a x : ℝ}
    (ha : Real.sin (Real.pi*((n:ℝ)*a))=0)
    (hxd : 0 < |x-a|) (hnear : |x-a| ≤ gridGap N) :
    let C := (n:ℝ)^(-s) * (Real.pi*(n:ℝ))^(-t)
    C*|x-a|^(-t) ≤ sineTerm s t n x ∧
      sineTerm s t n x ≤ (1-gridGap N)^(-t) * C*|x-a|^(-t) := by
  let d := |x-a|
  let z := Real.pi*(n:ℝ)*d
  let B := (n:ℝ)^(-s) * (Real.pi*(n:ℝ))^(-t)
  change B*d^(-t) ≤ sineTerm s t n x ∧ _
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hnNr : (n:ℝ)≤N := by exact_mod_cast hnN
  have hN : (0:ℝ)<N := hnR.trans_le hnNr
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (hn.trans_le hnN)
  have hz : 0<z := mul_pos (mul_pos Real.pi_pos hnR) hxd
  have hz' : z ≤ 1/(N:ℝ) := by
    have h := mul_le_mul (show Real.pi*(n:ℝ)≤4*(N:ℝ) by
      exact mul_le_mul Real.pi_lt_four.le hnNr hnR.le (by norm_num)) hnear hxd.le (by positivity)
    exact h.trans_eq (by unfold gridGap; field_simp; ring)
  have hz1 : z≤1 := hz'.trans ((div_le_one hN).2 hN1)
  have he : z^2/4≤gridGap N := by
    have h := pow_le_pow_left₀ hz.le hz' 2
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    convert h using 1
    unfold gridGap
    field_simp
  have hδ1 : gridGap N < 1 := by
    unfold gridGap
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  have hs := sin_relative_bounds hz hz1 he
  have hpos : 0<(1-gridGap N)*z := mul_pos (sub_pos.mpr hδ1) hz
  have hspos : 0<Real.sin z := hpos.trans_le hs.1
  have hS : |Real.sin (Real.pi*((n:ℝ)*x))| = Real.sin z := by
    rw [sine_at_integer_phase n ha]
    have hh : Real.pi*((n:ℝ)*(x-a)) = (Real.pi*(n:ℝ))*(x-a) := by ring
    rw [hh]
    rcases le_total 0 (x-a) with hh0|hh0
    · have hz'' : z = (Real.pi*(n:ℝ))*(x-a) := by simp [z,d,abs_of_nonneg hh0]
      rw [← hz'',abs_of_pos hspos]
    · rw [show (Real.pi*(n:ℝ))*(x-a) = -z by rw [show z = (Real.pi*(n:ℝ))*(-(x-a)) by simp [z,d,abs_of_nonpos hh0]]; ring]
      rw [Real.sin_neg,abs_neg,abs_of_pos hspos]
  have hL := Real.rpow_le_rpow_of_nonpos hspos hs.2 (neg_nonpos.mpr ht.le)
  have hU := Real.rpow_le_rpow_of_nonpos hpos hs.1 (neg_nonpos.mpr ht.le)
  rw [sineTerm,hS]
  have hM : z^(-t) = (Real.pi*(n:ℝ))^(-t)*d^(-t) :=
    Real.mul_rpow (by positivity) hxd.le
  rw [hM] at hL
  rw [Real.mul_rpow (sub_nonneg.mpr hδ1.le) hz.le,hM] at hU
  constructor
  · simpa [B,mul_assoc] using mul_le_mul_of_nonneg_left hL (Real.rpow_nonneg hnR.le (-s))
  · have hh := mul_le_mul_of_nonneg_left hU (Real.rpow_nonneg hnR.le (-s))
    exact hh.trans_eq (by ring)

#print axioms sinePrefix_off_grid_bound
#print axioms sineTerm_regular_bound
#print axioms sineTerm_singular_bounds
end FlintHills
