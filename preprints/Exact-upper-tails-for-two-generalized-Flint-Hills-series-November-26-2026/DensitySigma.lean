import DensityProxy

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace FlintHills

theorem densityMeasure_mono_irr (g : ℝ → ℝ) {A B : Set ℝ}
    (h : ∀ x ∈ Icc (0:ℝ) 1, Irrational x → x∈A → x∈B) :
    densityMeasure g A ≤ densityMeasure g B := by
  have hnull := densityMeasure_countable_null g (Set.countable_range ((↑) : ℚ → ℝ))
  rw [← densityMeasure_Icc_inter g A, ← densityMeasure_Icc_inter g B]
  have hzero : densityMeasure g ((Icc (0:ℝ) 1 ∩ A) \ Set.range ((↑) : ℚ → ℝ)) =
      densityMeasure g (Icc (0:ℝ) 1 ∩ A) := measure_diff_null hnull
  rw [← hzero]
  exact measure_mono fun x hx => ⟨hx.1.1,h x hx.1.1 hx.2 hx.1.2⟩

noncomputable def densityProxyConstant (g : ℝ → ℝ) (s t : ℝ) (N : ℕ) : ℝ :=
  ∑ r ∈ prefixRationalPoles N, poleSides (r:ℝ) * (r.den:ℝ)^(-(1+s/t)) * g (r:ℝ)

private theorem poleSides_le_two (x : ℝ) : poleSides x ≤ 2 := by
  unfold poleSides; split <;> norm_num

noncomputable def densityPoleSeries (g : ℝ → ℝ) (p : ℝ) : ℝ :=
  ∑' r : ℚ, if r ∈ Icc (0:ℚ) 1 then
    poleSides (r:ℝ) * (r.den:ℝ)^(-(1+p)) * g (r:ℝ) else 0

theorem densityProxyConstant_tendsto (g : ℝ → ℝ) {s t B : ℝ} (hp : 1<s/t)
    (hga : ∀ x ∈ Icc (0:ℝ) 1, 0≤g x) (hB : ∀ x ∈ Icc (0:ℝ) 1, g x≤B) :
    Tendsto (densityProxyConstant g s t) atTop (𝓝 (densityPoleSeries g (s/t))) := by
  classical
  let w (r : ℚ) : ℝ := if r ∈ Icc (0:ℚ) 1 then
    poleSides (r:ℝ) * (r.den:ℝ)^(-(1+s/t)) * g (r:ℝ) else 0
  have hw (r : ℚ) : 0 ≤ w r := by
    dsimp [w]; split
    · rename_i hr
      have hrg : (r:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by exact_mod_cast hr.1,by exact_mod_cast hr.2⟩
      exact mul_nonneg (mul_nonneg (poleSides_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (hga _ hrg)
    · exact le_rfl
  have hwbd (r : ℚ) : w r ≤ B * proxyMassWeight (s/t) r := by
    by_cases hr : r ∈ Icc (0:ℚ) 1
    · simp only [w,proxyMassWeight,if_pos hr]
      have hrg : (r:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by exact_mod_cast hr.1,by exact_mod_cast hr.2⟩
      have h1 := mul_le_mul_of_nonneg_right (poleSides_le_two (r:ℝ)) (Real.rpow_nonneg (Nat.cast_nonneg r.den) (-(1+s/t)))
      calc
        _ ≤ (2*(r.den:ℝ)^(-(1+s/t))) * B :=
          mul_le_mul h1 (hB _ hrg) (hga _ hrg) (by positivity)
        _ = _ := by ring
    · simp only [w,proxyMassWeight,if_neg hr,mul_zero,le_rfl]
  have hsum : Summable w := Summable.of_nonneg_of_le hw hwbd ((proxyMassWeight_summable hp).mul_left B)
  let f (N : ℕ) (r : ℚ) : ℝ := if r ∈ prefixRationalPoles N then w r else 0
  have hlr (r : ℚ) : Tendsto (fun N => f N r) atTop (𝓝 (w r)) := by
    apply (tendsto_const_nhds (x := w r)).congr'
    filter_upwards [eventually_ge_atTop r.den] with N hN
    by_cases hr : r ∈ Icc (0:ℚ) 1
    · simp only [f, if_pos ((prefixRationalPoles_mem N r).2 ⟨hr,hN⟩)]
    · have hh : r ∉ prefixRationalPoles N := fun hh => hr ((prefixRationalPoles_mem N r).1 hh).1
      simp only [f,if_neg hh,w,if_neg hr]
  have hb : ∀ᶠ N : ℕ in atTop, ∀ r : ℚ, ‖f N r‖ ≤ w r := by
    apply Filter.Eventually.of_forall
    intro N r
    dsimp [f]
    split
    · rw [abs_of_nonneg (hw r)]
    · rw [abs_zero]; exact hw r
  have h := tendsto_tsum_of_dominated_convergence hsum hlr hb
  have he (N : ℕ) : (∑' r, f N r) = densityProxyConstant g s t N := by
    rw [tsum_eq_sum (s := prefixRationalPoles N) (fun r hr => if_neg hr)]
    apply Finset.sum_congr rfl
    intro r hr
    simp only [f,w,if_pos hr,if_pos ((prefixRationalPoles_mem N r).1 hr).1]
  simpa only [he,densityPoleSeries,w] using h

noncomputable def scaledDensitySigmaPrefixTail (g : ℝ → ℝ) (s t : ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  u^(1/t) * (densityMeasure g {x | u < sigmaPrefix s t N x}).toReal

noncomputable def scaledDensitySigmaTail (g : ℝ → ℝ) (s t u : ℝ) : ℝ :=
  u^(1/t) * (densityMeasure g {x | ENNReal.ofReal u < sigmaFull s t x}).toReal

theorem density_sigma_prefix_tail (g : ℝ → ℝ) (s : ℝ) {t B : ℝ} (ht : 0<t)
    (hg : Continuous g) (hga : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ g x)
    (hB : ∀ x ∈ Icc (0:ℝ) 1, g x ≤ B) (N : ℕ) :
    Tendsto (scaledDensitySigmaPrefixTail g s t N) atTop (𝓝 (densityProxyConstant g s t N)) := by
  have hlow := density_proxy_prefix_tail g s ht hg hga hB lowerCutoff N
  have hhigh := density_proxy_prefix_tail g s ht hg hga hB (fun _ => 0) N
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    apply mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (densityMeasure_ne_top hB _)
      (densityMeasure_mono_irr g ?_)) (Real.rpow_nonneg hu _)
    intro x hx hI h
    exact (show u < proxyPrefix s t lowerCutoff N x from h).trans_le
      (Finset.sum_le_sum fun r _ => sigmaByRational_lower s ht x hI r)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    apply mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (densityMeasure_ne_top hB _)
      (densityMeasure_mono_irr g ?_)) (Real.rpow_nonneg hu _)
    intro x hx hI h
    exact (show u < sigmaPrefix s t N x from h).trans_le
      (Finset.sum_le_sum fun r _ => sigmaByRational_upper s ht x hI r)



theorem weighted_proxy_remainder_le (g : ℝ → ℝ) {B s t v : ℝ} (ht : 1 < t) (hst : t < s)
    (hga : ∀ x ∈ Icc (0:ℝ) 1, 0≤g x) (hB : ∀ x ∈ Icc (0:ℝ) 1, g x≤B)
    (N : ℕ) (hv : 0 < v) :
    v^(1/t) * (densityMeasure g {x | ENNReal.ofReal v < proxyRest s t N x}).toReal ≤
      B * sigmaRestConstant s t N := by
  have hb0 : 0≤B := (hga 0 (by norm_num)).trans (hB 0 (by norm_num))
  let A : Set ℝ := {x | ENNReal.ofReal v < proxyRest s t N x}
  have hμ : densityMeasure g A ≤ ENNReal.ofReal B * sineIntervalMeasure A :=
    densityMeasure_mono_const hB A
  have hf : ENNReal.ofReal B * sineIntervalMeasure A ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have h := ENNReal.toReal_mono hf hμ
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb0] at h
  calc
    _ ≤ v^(1/t) * (B*(sineIntervalMeasure A).toReal) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hv.le _)
    _ = B * (v^(1/t)*(sineIntervalMeasure A).toReal) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (scaled_proxy_remainder_le ht hst N hv) hb0
theorem scaledDensitySigmaTail_le_split (g : ℝ → ℝ) {B s t η u : ℝ}
    (ht : 1 < t) (hst : t < s) (hga : ∀ x ∈ Icc (0:ℝ) 1, 0≤g x)
    (hB : ∀ x ∈ Icc (0:ℝ) 1, g x≤B)
    (hη : 0 < η) (hη1 : η < 1) (N : ℕ) (hu : 0 < u) :
    scaledDensitySigmaTail g s t u ≤
      (1-η)^(-(1/t)) * scaledDensitySigmaPrefixTail g s t N ((1-η)*u) +
      η^(-(1/t)) * (B * sigmaRestConstant s t N) := by
  let A : Set ℝ := {x | (1-η)*u < sigmaPrefix s t N x}
  let R : Set ℝ := {x | ENNReal.ofReal (η*u) < proxyRest s t N x}
  have hA0 : 0 ≤ (1-η)*u := mul_nonneg (sub_nonneg.mpr hη1.le) hu.le
  have hR0 : 0 < η*u := mul_pos hη hu
  have hun : densityMeasure g {x | ENNReal.ofReal u < sigmaFull s t x} ≤
      densityMeasure g (A ∪ R) := by
    apply densityMeasure_mono_irr g
    intro x hx hI h
    by_contra hh
    have hA : sigmaPrefix s t N x ≤ (1-η)*u := le_of_not_gt (fun h => hh (Or.inl h))
    have hR : proxyRest s t N x ≤ ENNReal.ofReal (η*u) := le_of_not_gt (fun h => hh (Or.inr h))
    apply (not_le_of_gt (show ENNReal.ofReal u < sigmaFull s t x from h))
    calc
      _ ≤ ENNReal.ofReal (sigmaPrefix s t N x) + proxyRest s t N x :=
        sigmaFull_le_prefix_add_proxyRest (zero_lt_one.trans ht) N x hx hI
      _ ≤ ENNReal.ofReal ((1-η)*u) + ENNReal.ofReal (η*u) :=
        add_le_add (ENNReal.ofReal_le_ofReal hA) hR
      _ = _ := by rw [← ENNReal.ofReal_add hA0 hR0.le]; congr 1; ring
  have hmul := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨densityMeasure_ne_top hB A,densityMeasure_ne_top hB R⟩)
    (hun.trans (measure_union_le A R))
  rw [ENNReal.toReal_add (densityMeasure_ne_top hB A) (densityMeasure_ne_top hB R)] at hmul
  have hscale (a : ℝ) (ha : 0 < a) : u^(1/t) = a^(-(1/t)) * (a*u)^(1/t) := by
    rw [Real.mul_rpow ha.le hu.le,Real.rpow_neg ha.le]
    field_simp [(Real.rpow_pos_of_pos ha (1/t)).ne']
  calc
    _ ≤ u^(1/t) * ((densityMeasure g A).toReal + (densityMeasure g R).toReal) :=
      mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hu.le _)
    _ = (1-η)^(-(1/t)) * scaledDensitySigmaPrefixTail g s t N ((1-η)*u) +
        η^(-(1/t)) * ((η*u)^(1/t) * (densityMeasure g R).toReal) := by
      rw [mul_add]
      congr 1
      · rw [scaledDensitySigmaPrefixTail, ← mul_assoc, ← hscale (1-η) (sub_pos.mpr hη1)]
      · rw [← mul_assoc, ← hscale η hη]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left
      (weighted_proxy_remainder_le g ht hst hga hB N hR0) (Real.rpow_nonneg hη.le _)) _

/-- Exact upper-tail constant under any continuous nonnegative density on [0,1]. -/
theorem density_sigma_infinite_tail (g : ℝ → ℝ) {B s t : ℝ} (ht : 1 < t) (hst : t < s)
    (hg : Continuous g) (hga : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ g x)
    (hB : ∀ x ∈ Icc (0:ℝ) 1, g x≤B) :
    Tendsto (scaledDensitySigmaTail g s t) atTop (𝓝 (densityPoleSeries g (s/t))) := by
  have ht0 := zero_lt_one.trans ht
  have hp : 1 < s/t := (lt_div_iff₀ ht0).2 (by simpa using hst)
  have hE : Tendsto (fun N => B * sigmaRestConstant s t N) atTop (𝓝 0) := by
    change Tendsto (fun N => B*((1/(1-1/t))*proxyMassReal (s/t) N)) atTop (𝓝 0)
    simpa only [mul_zero] using ((proxyMassReal_tendsto_zero hp).const_mul (1/(1-1/t))).const_mul B
  have hscale : Tendsto (fun η : ℝ => (1-η)^(-(1/t))) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have hK : ContinuousAt (fun η : ℝ => 1-η) (0:ℝ) := by fun_prop
    have h := (hK.rpow_const (p := -(1/t)) (Or.inl (by norm_num))).tendsto
    simpa using h.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  apply tail_transfer (scaledDensitySigmaTail g s t) (scaledDensitySigmaPrefixTail g s t)
    (densityProxyConstant g s t) (fun N => B * sigmaRestConstant s t N) _
    (fun η => (1-η)^(-(1/t))) (fun η => η^(-(1/t)))
    (density_sigma_prefix_tail g s ht0 hg hga hB) (densityProxyConstant_tendsto g hp hga hB) hE hscale
  · intro N
    filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    apply mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (densityMeasure_ne_top hB _)
      (densityMeasure_mono_irr g ?_)) (Real.rpow_nonneg hu _)
    intro x _ hI hx
    have hf : 0 < sigmaPrefix s t N x := lt_of_le_of_lt hu hx
    exact ((ENNReal.ofReal_lt_ofReal_iff hf).2 hx).trans_le (sigmaPrefix_le_full_of_irr s t N x hI)
  · intro η hη hη1 N
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu using
      scaledDensitySigmaTail_le_split g ht hst hga hB hη hη1 N hu

/-- Ordinary real-valued tail under a continuous, bounded nonnegative density. -/
theorem density_sigma_infinite_real_tail (g : ℝ → ℝ) {B s t : ℝ} (ht : 1 < t) (hst : t < s)
    (hg : Continuous g) (hga : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ g x)
    (hB : ∀ x ∈ Icc (0:ℝ) 1, g x≤B) :
    Tendsto (fun u : ℝ => u^(1/t) *
      (densityMeasure g {x | u < (sigmaFull s t x).toReal}).toReal) atTop
      (𝓝 (densityPoleSeries g (s/t))) := by
  have hAE : ∀ᵐ x ∂densityMeasure g, sigmaFull s t x ≠ ⊤ :=
    (withDensity_absolutelyContinuous _ _).ae_le (sigmaFull_ae_ne_top ht hst)
  apply (density_sigma_infinite_tail g ht hst hg hga hB).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  unfold scaledDensitySigmaTail
  congr 2
  apply measure_congr
  filter_upwards [hAE] with x hx
  exact propext (ENNReal.ofReal_lt_iff_lt_toReal hu hx)

#print axioms density_sigma_infinite_real_tail
end FlintHills
