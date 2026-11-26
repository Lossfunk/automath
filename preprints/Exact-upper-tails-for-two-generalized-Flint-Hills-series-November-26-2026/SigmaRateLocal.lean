import SigmaInterpretation
import RateUniform

open GenContFract
open GenContFract (of)
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace FlintHills
open HarmonicSine

theorem cf_positive_index_den_injective (x : ℝ) (hx : Irrational x) :
    Function.Injective (fun j : ℕ => (x.convergent (j+1)).den) := by
  have hm : StrictMono (fun j : ℕ => (of x).dens (j+1)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    have h := cf_den_growth x hx n
    have h₁ := of_den_one_le x hx n
    change (of x).dens (n+1) < (of x).dens (n+1+1)
    linarith
  intro n m h
  apply hm.injective
  change (of x).dens (n+1) = (of x).dens (m+1)
  change (x.convergent (n+1)).den = (x.convergent (m+1)).den at h
  rw [(conts_eq_reduced_convergent x hx (n+1)).2,(conts_eq_reduced_convergent x hx (m+1)).2,h]

noncomputable def cfFixedDenFiber (x : ℝ) (P : Finset ℚ) (q : ℕ) : Finset ℚ := by
  classical
  exact P.filter (fun r => (∃ j, x.convergent j = r) ∧ r.den=q)

/-- At most two selected convergents per denominator, including the zeroth. -/
theorem cf_fixed_den_fiber_card_le_two (x : ℝ) (hx : Irrational x) (P : Finset ℚ) (q : ℕ) :
    (cfFixedDenFiber x P q).card ≤ 2 := by
  classical
  let S := cfFixedDenFiber x P q
  let h (r : ℚ) : Bool := decide (x.convergent 0 = r)
  have hi : Set.InjOn h (S : Set ℚ) := by
    intro a ha b hb hab
    obtain ⟨_,⟨i,hi⟩,ha'⟩ := Finset.mem_filter.mp (show a∈P.filter _ from ha)
    obtain ⟨_,⟨j,hj⟩,hb'⟩ := Finset.mem_filter.mp (show b∈P.filter _ from hb)
    dsimp [h] at hab
    have hh : x.convergent 0 = a ↔ x.convergent 0 = b := decide_eq_decide.mp hab
    by_cases h0 : x.convergent 0 = a
    · exact h0.symm.trans (hh.mp h0)
    · have hb0 := fun z => h0 (hh.mpr z)
      cases i with
      | zero => exact (h0 hi).elim
      | succ i =>
        cases j with
        | zero => exact (hb0 hj).elim
        | succ j =>
          have hij : i=j := cf_positive_index_den_injective x hx
            (by change (x.convergent (i+1)).den = (x.convergent (j+1)).den; rw [hi,hj,ha',hb'])
          exact hi.symm.trans (hij ▸ hj)
  have := Finset.card_le_card_of_injOn h (t := (Finset.univ : Finset Bool)) (fun _ _ => Finset.mem_univ _) hi
  simpa using this

theorem cf_quantitative_sum_bound (x : ℝ) (hx : Irrational x) (N : ℕ)
    (F : ℚ → ℝ) (w : ℕ → ℝ) (hw : ∀ q,0≤w q)
    (hF0 : ∀ r, (¬∃ j, x.convergent j = r) → F r = 0)
    (hF : ∀ r ∈ prefixRationalPoles N, F r ≤ w r.den) :
    (∑ r ∈ prefixRationalPoles N, F r) ≤ 2*∑ k ∈ Finset.range N, w (k+1) := by
  classical
  let P := prefixRationalPoles N
  let Q := Finset.Ico 1 (N+1)
  have hmr (r : ℚ) (hr : r∈P) : r.den ∈ Q := by
    rw [Finset.mem_Ico]
    exact ⟨r.den_pos,Nat.lt_succ_of_le ((prefixRationalPoles_mem N r).mp hr).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := Rat.den) hmr F]
  have heq : (∑ k ∈ Q, w k) = ∑ k ∈ Finset.range N, w (k+1) := by
    dsimp [Q]
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl (fun k _ => congrArg w (by omega))
  rw [← heq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  let T := P.filter fun r => r.den=q
  let U := P.filter (fun r => (∃ j, x.convergent j = r) ∧ r.den=q)
  have hh : (∑ r ∈ T, F r) = ∑ r ∈ U, F r := by
    apply (Finset.sum_subset (show U ⊆ T by
      intro r hr
      obtain ⟨h₁,_,h₂⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨h₁,h₂⟩) ?_).symm
    intro r hr hru
    apply hF0
    intro hh
    exact hru (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1,hh,(Finset.mem_filter.mp hr).2⟩)
  change (∑ r ∈ T, F r) ≤ _
  rw [hh]
  calc
    _ ≤ ∑ r ∈ U, w q := by
      apply Finset.sum_le_sum
      intro r hr
      obtain ⟨hr',_,hqr⟩ := Finset.mem_filter.mp hr
      rw [← hqr]
      exact hF r hr'
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cf_fixed_den_fiber_card_le_two x hx P q) (hw q)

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

theorem sigmaPrefix_off_grid_bound (s : ℝ) {t : ℝ} (ht : 0<t) {N : ℕ} (hN : 0<N)
    {x : ℝ} (hx : Irrational x) (hfar : ∀ a ∈ prefixPoles N, gridGap N ≤ |x-a|) :
    sigmaPrefix s t N x ≤ 2*(gridGap N)^(-t) * sinePrefixSimpleSum (s+t) N := by
  unfold sigmaPrefix
  have hd := gridGap_pos hN
  have h := cf_quantitative_sum_bound x hx N (sigmaByRational s t x)
    (fun q => (gridGap N)^(-t)*(q:ℝ)^(-(s+t)))
    (fun q => mul_nonneg (Real.rpow_nonneg hd.le _) (Real.rpow_nonneg (Nat.cast_nonneg q) _))
    (fun r h => sigmaByRational_zero s t x r h) (by
      intro r hr
      apply pole_proxy_upper_at_dist s ht x hx r (gridGap_pos hN)
      apply hfar
      rw [← prefixRationalPoles_cast N]
      exact Finset.mem_map.mpr ⟨r,hr,rfl⟩)
  rw [← Finset.mul_sum] at h
  simpa only [sinePrefixSimpleSum,mul_assoc] using h

noncomputable def sigmaPrefixRegularBound (s t : ℝ) (N : ℕ) : ℝ :=
  2*(2:ℝ)^t*(N:ℝ)^t*sinePrefixSimpleSum s N

theorem sigmaPrefixRegularBound_nonneg (s t : ℝ) (N : ℕ) :
    0 ≤ sigmaPrefixRegularBound s t N := by
  unfold sigmaPrefixRegularBound
  have := sinePrefixSimpleSum_nonneg s N
  positivity

/-- Bound all the other convergent terms near a reduced rational pole.
The denominator fibers cost at most two, not a factor of N. -/
theorem sigmaPrefix_local_upper (s : ℝ) {t : ℝ} (ht : 0<t) {N : ℕ} {a : ℚ}
    (ha : a∈prefixRationalPoles N) {x : ℝ} (hx : Irrational x)
    (hxd : 0 < |x-(a:ℝ)|) (hnear : |x-(a:ℝ)|≤gridGap N) :
    sigmaPrefix s t N x ≤ (a.den:ℝ)^(-(s+t))*|x-(a:ℝ)|^(-t) +
      sigmaPrefixRegularBound s t N := by
  classical
  let F (r : ℚ) := if r=a then 0 else sigmaByRational s t x r
  have hq : (0:ℝ)<a.den := by exact_mod_cast a.den_pos
  have haN : (a.den:ℝ)≤N := by exact_mod_cast ((prefixRationalPoles_mem N a).1 ha).2
  have hother (r : ℚ) (hr : r∈prefixRationalPoles N) :
      F r ≤ (2:ℝ)^t*(N:ℝ)^t*(r.den:ℝ)^(-s) := by
    unfold F
    split
    · positivity
    · rename_i hne
      have hrp : (0:ℝ)<r.den := by exact_mod_cast r.den_pos
      have hrN : (r.den:ℝ)≤N := by exact_mod_cast ((prefixRationalPoles_mem N r).1 hr).2
      have hsep := rational_pole_separation (Ne.symm hne)
      have hδ : gridGap N ≤ 1/(4*(a.den:ℝ)*(r.den:ℝ)) := by
        unfold gridGap
        apply one_div_le_one_div_of_le (by positivity)
        rw [pow_two]
        nlinarith [mul_le_mul haN hrN hrp.le (show (0:ℝ)≤N by positivity)]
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
      have hq' := Real.rpow_le_rpow hq.le haN ht.le
      exact h.trans (by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hq' (by positivity))
  have h := cf_quantitative_sum_bound x hx N F
    (fun q => (2:ℝ)^t*(N:ℝ)^t*(q:ℝ)^(-s))
    (fun q => by positivity) (fun r hr => by simp [F,sigmaByRational_zero s t x r hr]) hother
  rw [← Finset.mul_sum] at h
  have h₁ : (∑ r ∈ prefixRationalPoles N, F r) ≤ sigmaPrefixRegularBound s t N := by
    simpa only [sigmaPrefixRegularBound,sinePrefixSimpleSum,mul_assoc] using h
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

#print axioms cf_quantitative_sum_bound
#print axioms sigmaPrefix_off_grid_bound
#print axioms sigmaPrefix_local_upper
end FlintHills
