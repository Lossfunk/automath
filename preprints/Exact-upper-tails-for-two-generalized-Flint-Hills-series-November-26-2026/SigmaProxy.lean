import SigmaApproximants
import SineInterpretation

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace FlintHills

noncomputable def rationalPoleTerm (s t : ℝ) (r : ℚ) (K : ℝ) (x : ℝ) : ℝ :=
  (r.den:ℝ)^(-(s+t)) * (max 0 (|x-(r:ℝ)|⁻¹-K))^t

theorem rationalPoleTerm_nonneg (s t : ℝ) (r : ℚ) (K x : ℝ) :
    0 ≤ rationalPoleTerm s t r K x := by
  unfold rationalPoleTerm
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Real.rpow_nonneg (le_max_left _ _) _)

theorem rationalPoleTerm_continuousAt (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (r : ℚ) (K : ℝ) {x : ℝ}
    (hx : x ≠ (r:ℝ)) : ContinuousAt (rationalPoleTerm s t r K) x := by
  have hc : Continuous (fun y : ℝ => |y - (r:ℝ)|) := by fun_prop
  have hi := (hc.continuousAt (x := x)).inv₀ (abs_pos.mpr (sub_ne_zero.mpr hx)).ne'
  have h0 : ContinuousAt (fun _ : ℝ => (0:ℝ)) x := continuousAt_const
  have hK : ContinuousAt (fun _ : ℝ => K) x := continuousAt_const
  have hm := h0.max (hi.sub hK)
  apply continuousAt_const.mul
  apply hm.rpow_const
  exact Or.inr ht

private theorem rationalPoleTerm_local (s : ℝ) {t : ℝ} (ht : 0 < t) (r : ℚ) (K : ℝ) :
    Tendsto (fun x : ℝ => |x-(r:ℝ)|^t * rationalPoleTerm s t r K x)
      (𝓝[≠] (r:ℝ)) (𝓝 ((r.den:ℝ)^(-(s+t)))) := by
  let Q := (r.den:ℝ)^(-(s+t))
  have hc : Continuous (fun x : ℝ => Q * (max 0 (1 - K*|x-(r:ℝ)|))^t) := by
    apply continuous_const.mul
    apply Continuous.rpow_const ?_ (fun _ => Or.inr ht.le)
    fun_prop
  have hl := (hc.continuousAt (x := (r:ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := ({(r:ℝ)} : Set ℝ)ᶜ))
  simp only [sub_self,abs_zero,mul_zero,sub_zero,max_eq_right zero_le_one,Real.one_rpow,mul_one] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin (s := ({(r:ℝ)}:Set ℝ)ᶜ)] with x hx
  have hxd : 0 < |x-(r:ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (by simpa using hx))
  have hm : |x-(r:ℝ)| * max 0 (|x-(r:ℝ)|⁻¹-K) =
      max 0 (1-K*|x-(r:ℝ)|) := by
    rw [mul_max_of_nonneg _ _ hxd.le, mul_zero, mul_sub, mul_inv_cancel₀ hxd.ne',mul_comm K]
  unfold rationalPoleTerm
  rw [← hm,Real.mul_rpow hxd.le (le_max_left _ _)]
  ring

noncomputable def proxyPrefix (s t : ℝ) (K : ℚ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ r ∈ prefixRationalPoles N, rationalPoleTerm s t r (K r) x

theorem proxyPrefix_nonneg (s t : ℝ) (K : ℚ → ℝ) (N : ℕ) (x : ℝ) :
    0 ≤ proxyPrefix s t K N x :=
  Finset.sum_nonneg (fun r _ => rationalPoleTerm_nonneg s t r (K r) x)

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

theorem proxyPrefix_local (s : ℝ) {t : ℝ} (ht : 0 < t) (K : ℚ → ℝ) (N : ℕ)
    (r : ℚ) (hr : r ∈ prefixRationalPoles N) :
    Tendsto (fun x : ℝ => |x-(r:ℝ)|^t * proxyPrefix s t K N x)
      (𝓝[≠] (r:ℝ)) (𝓝 ((r.den:ℝ)^(-(s+t)))) := by
  classical
  have h (z : ℚ) (_ : z ∈ prefixRationalPoles N) :
      Tendsto (fun x : ℝ => |x-(r:ℝ)|^t * rationalPoleTerm s t z (K z) x) (𝓝[≠] (r:ℝ))
        (𝓝 (if z=r then (r.den:ℝ)^(-(s+t)) else 0)) := by
    by_cases hz : z = r
    · subst z
      simpa using rationalPoleTerm_local s ht r (K r)
    · rw [if_neg hz]
      have hne : (r:ℝ) ≠ (z:ℝ) := fun H => hz (Rat.cast_injective H.symm)
      have hc := rationalPoleTerm_continuousAt s ht.le z (K z) hne
      have hd : Continuous (fun x : ℝ => |x-(r:ℝ)|) := by fun_prop
      have hd' := ((hd.continuousAt (x := (r:ℝ))).rpow_const (p := t) (Or.inr ht.le)).mul hc
      have hh := hd'.tendsto.mono_left (nhdsWithin_le_nhds (s := ({(r:ℝ)}:Set ℝ)ᶜ))
      simpa only [sub_self,abs_zero,Real.zero_rpow ht.ne',zero_mul] using hh
  have hsum := tendsto_finset_sum (prefixRationalPoles N) h
  simpa [proxyPrefix,Finset.mul_sum,Finset.sum_ite_eq',hr] using hsum

private theorem power_model_tail (P : Finset ℝ) (f c : ℝ → ℝ)
    {t : ℝ} (ht : 0 < t)
    (hP : ∀ a ∈ P, a ∈ Icc (0:ℝ) 1)
    (hf : ∀ x, 0 ≤ f x) (hc : ∀ a ∈ P,0 ≤ c a)
    (hlocal : ∀ a ∈ P, Tendsto (fun x : ℝ => |x-a|^t * f x) (𝓝[≠] a) (𝓝 (c a)))
    (hcont : ContinuousOn f ((Icc (0:ℝ) 1) \ (P : Set ℝ))) :
    Tendsto (fun u : ℝ => u^(1/t) * (sineIntervalMeasure {x | u < f x}).toReal)
      atTop (𝓝 (∑ a ∈ P, poleSides a * (c a)^(1/t))) := by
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
  have h := (finite_poles_from_local P (fun x => (f x)^(1/t)) (fun a => (c a)^(1/t))
    hP (fun a ha => Real.rpow_nonneg (hc a ha) _) hl hC).comp (tendsto_rpow_atTop hp)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  change u^(1/t) * (volume ((Icc (0:ℝ) 1 \ (P:Set ℝ)) ∩ {x | u^(1/t) < (f x)^(1/t)})).toReal =
    u^(1/t) * ((volume.restrict (Icc (0:ℝ) 1)) {x | u < f x}).toReal
  rw [Measure.restrict_apply' measurableSet_Icc, inter_comm {x | u < f x}]
  have heq : ((Icc (0:ℝ) 1 \ (P:Set ℝ)) ∩ {x | u^(1/t) < (f x)^(1/t)}) =
      (Icc (0:ℝ) 1 ∩ {x | u < f x}) \ (P : Set ℝ) := by
    ext x
    simp only [mem_inter_iff,mem_diff,mem_setOf_eq,Real.rpow_lt_rpow_iff hu (hf x) hp]
    tauto
  rw [heq,measure_diff_null (P.finite_toSet.countable.measure_zero _)]

/-- An upper pole model and every cutoff lower model have the same finite-prefix
tail law, with the same endpoint convention. -/
theorem proxy_prefix_tail (s : ℝ) {t : ℝ} (ht : 0<t) (K : ℚ → ℝ) (N : ℕ) :
    Tendsto (fun u : ℝ => u^(1/t) *
      (sineIntervalMeasure {x | u < proxyPrefix s t K N x}).toReal) atTop
      (𝓝 (∑ r ∈ prefixRationalPoles N, poleSides (r:ℝ) * (r.den:ℝ)^(-(1+s/t)))) := by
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
  have h₁ := power_model_tail (prefixPoles N) f c ht (fun _ => prefixPoles_subset N)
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
  change poleSides (r:ℝ)*(r.den:ℝ)^(-(1+s/t)) = poleSides (r:ℝ)*(c (r:ℝ))^(1/t)
  rw [hc, ← Real.rpow_mul (Nat.cast_nonneg _), show (-(s+t))*(1/t)= -(1+s/t) by field_simp; ring]

#print axioms proxy_prefix_tail
end FlintHills
