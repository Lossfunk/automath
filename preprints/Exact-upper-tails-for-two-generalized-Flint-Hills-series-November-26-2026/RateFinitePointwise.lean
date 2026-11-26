import RateLocal

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace FlintHills

noncomputable def sinePrefixRegularBound (s t : ℝ) (N : ℕ) : ℝ :=
  (N:ℝ)^t * ∑ k ∈ Finset.range N, (((k+1:ℕ):ℝ)^(-s))

noncomputable def sinePrefixSimpleSum (s : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (((k+1:ℕ):ℝ)^(-s))

theorem sinePrefixSimpleSum_nonneg (s : ℝ) (N : ℕ) : 0 ≤ sinePrefixSimpleSum s N :=
  Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem sinePrefixRegularBound_nonneg (s t : ℝ) (N : ℕ) :
    0 ≤ sinePrefixRegularBound s t N :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sinePrefixSimpleSum_nonneg s N)

theorem sinePrefix_local_quantitative (s : ℝ) {t : ℝ} (ht : 0<t) {N : ℕ} {r : ℚ}
    (hr : r∈prefixRationalPoles N) {x : ℝ} (hx : x∈Icc (0:ℝ) 1)
    (hxd : 0 < |x-(r:ℝ)|) (hnear : |x-(r:ℝ)| ≤ gridGap N) :
    prefixPoleCoefficient s t N (r:ℝ)*|x-(r:ℝ)|^(-t) ≤ sinePrefix s t N x ∧
      sinePrefix s t N x ≤ (1-gridGap N)^(-t) *
        prefixPoleCoefficient s t N (r:ℝ)*|x-(r:ℝ)|^(-t) +
          sinePrefixRegularBound s t N := by
  classical
  let c (k : ℕ) : ℝ := if Real.sin (Real.pi*(((k+1:ℕ):ℝ)*(r:ℝ)))=0 then
      (((k+1:ℕ):ℝ)^(-s))*(Real.pi*((k+1:ℕ):ℝ))^(-t) else 0
  let D := |x-(r:ℝ)|^(-t)
  let C := (1-gridGap N)^(-t)
  have hLow (k : ℕ) (hk : k ∈ Finset.range N) :
      c k * D ≤ sineTerm s t (k+1) x := by
    have hkn : k+1≤N := by have := Finset.mem_range.mp hk; omega
    unfold c
    split
    · exact (sineTerm_singular_bounds s ht (Nat.succ_pos k) hkn ‹_› hxd hnear).1
    · simpa using sineTerm_nonneg s t (k+1) x
  have hHigh (k : ℕ) (hk : k ∈ Finset.range N) :
      sineTerm s t (k+1) x ≤ C*c k*D + (N:ℝ)^t * (((k+1:ℕ):ℝ)^(-s)) := by
    have hkn : k+1≤N := by have := Finset.mem_range.mp hk; omega
    have hq : (r.den:ℝ)≤N := by exact_mod_cast ((prefixRationalPoles_mem N r).1 hr).2
    unfold c
    split
    · have h := (sineTerm_singular_bounds s ht (Nat.succ_pos k) hkn ‹_› hxd hnear).2
      exact h.trans (le_add_of_nonneg_right (by positivity))
    · have h := sineTerm_regular_bound s ht (Nat.succ_pos k) hkn r hr hx hnear ‹_›
      have hpow := Real.rpow_le_rpow (Nat.cast_nonneg r.den) hq ht.le
      simpa only [mul_zero,zero_mul,zero_add] using h.trans (mul_le_mul_of_nonneg_right hpow (by positivity))
  constructor
  · unfold sinePrefix
    change (∑ k ∈ Finset.range N, c k)*D ≤ _
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hLow
  · unfold sinePrefix sinePrefixRegularBound
    change _ ≤ C*(∑ k ∈ Finset.range N, c k)*D + _
    rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hHigh

theorem prefixPoleCoefficient_le_simple (s : ℝ) {t : ℝ} (ht : 0<t) (N : ℕ) (a : ℝ) :
    prefixPoleCoefficient s t N a ≤ sinePrefixSimpleSum (s+t) N := by
  classical
  unfold prefixPoleCoefficient sinePrefixSimpleSum
  apply Finset.sum_le_sum
  intro k _
  split
  · have hn : (0:ℝ)<((k+1:ℕ):ℝ) := by positivity
    have h : ((k+1:ℕ):ℝ) ≤ Real.pi*((k+1:ℕ):ℝ) := by
      have := mul_le_mul_of_nonneg_right (show (1:ℝ)≤Real.pi by linarith [Real.pi_gt_three]) hn.le
      simpa using this
    have h' := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hn h (neg_nonpos.mpr ht.le)) (Real.rpow_nonneg hn.le (-s))
    rwa [← Real.rpow_add hn, show -s + -t = -(s+t) by ring] at h'
  · positivity

#print axioms sinePrefix_local_quantitative
#print axioms prefixPoleCoefficient_le_simple
end FlintHills
