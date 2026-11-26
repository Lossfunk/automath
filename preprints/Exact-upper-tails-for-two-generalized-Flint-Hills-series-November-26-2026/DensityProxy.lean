import DensityFinite

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace FlintHills
private theorem proxyPrefix_continuousOff (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (K : ℚ → ℝ) (N : ℕ) :
    ContinuousOn (proxyPrefix s t K N) (Icc (0:ℝ) 1 \ (prefixPoles N : Set ℝ)) := by
  intro a ha
  apply ContinuousAt.continuousWithinAt
  unfold proxyPrefix
  change Tendsto _ (𝓝 a) _
  apply tendsto_finset_sum
  intro r hr
  have hne : a ≠ (r:ℝ) := by
    intro h
    apply ha.2
    rw [h,← prefixRationalPoles_cast]
    exact Finset.mem_map.mpr ⟨r,hr,rfl⟩
  exact (rationalPoleTerm_continuousAt s ht r (K r) hne).tendsto

private theorem density_power_model_tail (g : ℝ → ℝ) (P : Finset ℝ) (f c : ℝ → ℝ)
    {t B : ℝ} (ht : 0 < t) (hg : Continuous g)
    (hga : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ g x) (hB : ∀ x ∈ Icc (0:ℝ) 1, g x ≤ B)
    (hP : ∀ a ∈ P, a ∈ Icc (0:ℝ) 1)
    (hf : ∀ x, 0 ≤ f x) (hc : ∀ a ∈ P,0 ≤ c a)
    (hlocal : ∀ a ∈ P, Tendsto (fun x : ℝ => |x-a|^t * f x) (𝓝[≠] a) (𝓝 (c a)))
    (hcont : ContinuousOn f ((Icc (0:ℝ) 1) \ (P : Set ℝ))) :
    Tendsto (fun u : ℝ => u^(1/t) * (densityMeasure g {x | u < f x}).toReal)
      atTop (𝓝 (∑ a ∈ P, poleSides a * (c a)^(1/t) * g a)) := by
  have hp : 0 < (1:ℝ)/t := one_div_pos.mpr ht
  have hl (a : ℝ) (ha : a ∈ P) : Tendsto (fun x : ℝ => |x-a| * (f x)^(1/t))
      (𝓝[≠] a) (𝓝 ((c a)^(1/t))) := by
    have hh := ((continuousAt_id.rpow_const (p := 1/t) (Or.inr hp.le)).tendsto.comp
      (hlocal a ha))
    apply hh.congr
    intro x
    change (|x-a| ^ t * f x) ^ (1/t) = _
    rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (hf x),
      ← Real.rpow_mul (abs_nonneg _), show t*(1/t)=1 by field_simp, Real.rpow_one]
  have hC : ContinuousOn (fun x : ℝ => (f x)^(1/t)) (Icc (0:ℝ) 1 \ (P : Set ℝ)) :=
    hcont.rpow_const (fun _ _ => Or.inr hp.le)
  have h := (density_finite_poles_from_local g P (fun x => (f x)^(1/t)) (fun a => (c a)^(1/t))
    hg hga hB hP (fun a ha => Real.rpow_nonneg (hc a ha) _) hl hC).comp (tendsto_rpow_atTop hp)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  change u^(1/t) * (densityMeasure g ((Icc (0:ℝ) 1 \ (P:Set ℝ)) ∩ {x | u^(1/t) < (f x)^(1/t)})).toReal =
    u^(1/t) * (densityMeasure g {x | u < f x}).toReal
  have heq : ((Icc (0:ℝ) 1 \ (P:Set ℝ)) ∩ {x | u^(1/t) < (f x)^(1/t)}) =
      (Icc (0:ℝ) 1 ∩ {x | u < f x}) \ (P : Set ℝ) := by
    ext x
    simp only [mem_inter_iff,mem_diff,mem_setOf_eq,Real.rpow_lt_rpow_iff hu (hf x) hp]
    tauto
  rw [heq,measure_diff_null (densityMeasure_countable_null g P.finite_toSet.countable), densityMeasure_Icc_inter]

theorem density_proxy_prefix_tail (g : ℝ → ℝ) (s : ℝ) {t B : ℝ} (ht : 0<t)
    (hg : Continuous g) (hga : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ g x)
    (hB : ∀ x ∈ Icc (0:ℝ) 1, g x≤B) (K : ℚ → ℝ) (N : ℕ) :
    Tendsto (fun u : ℝ => u^(1/t) *
      (densityMeasure g {x | u < proxyPrefix s t K N x}).toReal) atTop
      (𝓝 (∑ r ∈ prefixRationalPoles N, poleSides (r:ℝ) * (r.den:ℝ)^(-(1+s/t)) * g (r:ℝ))) := by
  classical
  let f := proxyPrefix s t K N
  let e : ℚ ↪ ℝ := ⟨Rat.cast,Rat.cast_injective⟩
  let c (x : ℝ) : ℝ := if hx : x ∈ Set.range e then ((Classical.choose hx).den:ℝ)^(-(s+t)) else 0
  have hc (r : ℚ) : c (r:ℝ) = (r.den:ℝ)^(-(s+t)) := by
    have hr : (r:ℝ)∈ Set.range e := ⟨r,rfl⟩
    dsimp [c]
    rw [dif_pos hr]
    have hy : ((Classical.choose hr : ℚ):ℝ) = (r:ℝ) := Classical.choose_spec hr
    rw [Rat.cast_injective hy]
  have h₁ := density_power_model_tail g (prefixPoles N) f c ht hg hga hB (fun _ => prefixPoles_subset N)
    (proxyPrefix_nonneg s t K N) (fun a ha => by
      rw [← prefixRationalPoles_cast N] at ha
      obtain ⟨r,_,rfl⟩ := Finset.mem_map.mp ha
      change 0 ≤ c (r:ℝ)
      rw [hc]; positivity)
    (fun a ha => by
      rw [← prefixRationalPoles_cast N] at ha
      obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp ha
      change Tendsto (fun x => |x-(r:ℝ)|^t*f x) (𝓝[≠] (r:ℝ)) (𝓝 (c (r:ℝ)))
      rw [hc]
      exact proxyPrefix_local s ht K N r hr)
    (proxyPrefix_continuousOff s ht.le K N)
  convert h₁ using 2
  rw [← prefixRationalPoles_cast N,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro r _
  change poleSides (r:ℝ)*(r.den:ℝ)^(-(1+s/t))*g (r:ℝ) = poleSides (r:ℝ)*(c (r:ℝ))^(1/t)*g (r:ℝ)
  rw [hc, ← Real.rpow_mul (Nat.cast_nonneg _), show (-(s+t))*(1/t)= -(1+s/t) by field_simp; ring]

#print axioms density_proxy_prefix_tail
end FlintHills
