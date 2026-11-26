import SigmaRemainder

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace FlintHills

noncomputable def sigmaPrefix (s t : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ r ∈ prefixRationalPoles N, sigmaByRational s t x r

noncomputable def proxyConstant (s t : ℝ) (N : ℕ) : ℝ :=
  ∑ r ∈ prefixRationalPoles N, poleSides (r:ℝ) * (r.den:ℝ)^(-(1+s/t))

private theorem poleSides_le_two (x : ℝ) : poleSides x ≤ 2 := by
  unfold poleSides; split <;> norm_num

theorem proxyConstant_tendsto {s t : ℝ} (hp : 1<s/t) :
    Tendsto (proxyConstant s t) atTop (𝓝 (2*totientPoleSeries (s/t))) := by
  classical
  let w (r : ℚ) : ℝ := if r ∈ Icc (0:ℚ) 1 then
    poleSides (r:ℝ) * (r.den:ℝ)^(-(1+s/t)) else 0
  have hw (r : ℚ) : 0 ≤ w r := by
    dsimp [w]; split
    · exact mul_nonneg (poleSides_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · exact le_rfl
  have hwbd (r : ℚ) : w r ≤ proxyMassWeight (s/t) r := by
    by_cases hr : r ∈ Icc (0:ℚ) 1
    · simp only [w,proxyMassWeight,if_pos hr]
      exact mul_le_mul_of_nonneg_right (poleSides_le_two _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · simp only [w,proxyMassWeight,if_neg hr,le_rfl]
  have hsum : Summable w := Summable.of_nonneg_of_le hw hwbd (proxyMassWeight_summable hp)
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
  have he (N : ℕ) : (∑' r, f N r) = proxyConstant s t N := by
    rw [tsum_eq_sum (s := prefixRationalPoles N) (fun r hr => if_neg hr)]
    apply Finset.sum_congr rfl
    intro r hr
    simp only [f,w,if_pos hr,if_pos ((prefixRationalPoles_mem N r).1 hr).1]
  have hl : (∑' r, w r) = 2*totientPoleSeries (s/t) := by
    rw [← rationalDenominatorMass_toReal_eq_totient hp]
    have hEq : (fun r : ℚ => ENNReal.ofReal (w r)) =
        fun r : ℚ => if r ∈ Icc (0:ℚ) 1 then
          ENNReal.ofReal (poleSides (r:ℝ) * (r.den:ℝ)^(-(1+s/t))) else 0 := by
      funext r; unfold w; split <;> simp
    rw [rationalDenominatorMass,← hEq,← ENNReal.ofReal_tsum_of_nonneg hw hsum,
      ENNReal.toReal_ofReal (tsum_nonneg hw)]
  simpa only [he,hl] using h

/-- With unit-interval Lebesgue measure, one can ignore rational inputs. -/
theorem rational_range_volume_zero :
    volume (Set.range ((↑) : ℚ → ℝ)) = 0 :=
  (Set.countable_range _).measure_zero _

private theorem interval_measure_ne_top (A : Set ℝ) : sineIntervalMeasure A ≠ ⊤ := by
  unfold sineIntervalMeasure
  rw [Measure.restrict_apply' measurableSet_Icc]
  refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_right)
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

theorem interval_measure_mono_irr {A B : Set ℝ}
    (h : ∀ x ∈ Icc (0:ℝ) 1, Irrational x → x∈A → x∈B) :
    sineIntervalMeasure A ≤ sineIntervalMeasure B := by
  unfold sineIntervalMeasure
  rw [Measure.restrict_apply' measurableSet_Icc, Measure.restrict_apply' measurableSet_Icc]
  have hnull : volume ((A ∩ Icc (0:ℝ) 1) \ Set.range ((↑) : ℚ → ℝ)) = _ :=
    measure_diff_null rational_range_volume_zero
  rw [← hnull]
  exact measure_mono fun x hx => ⟨h x hx.1.2 hx.2 hx.1.1,hx.1.2⟩

private theorem open_unit_of_irrational {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hI : Irrational x) : x ∈ Ioo (0:ℝ) 1 := by
  refine ⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩
  · intro h; exact hI ⟨0, Rat.cast_zero.trans h⟩
  · intro h; exact hI ⟨1, Rat.cast_one.trans h.symm⟩

theorem sigmaPrefix_le_full_of_irr (s t : ℝ) (N : ℕ) (x : ℝ) (hx : Irrational x) :
    ENNReal.ofReal (sigmaPrefix s t N x) ≤ sigmaFull s t x := by
  rw [sigmaFull_eq_rational s t x hx, sigmaPrefix,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sigmaByRational_nonneg _ _ _ _)]
  exact ENNReal.sum_le_tsum _

theorem sigmaFull_le_prefix_add_proxyRest {s t : ℝ} (ht : 0<t) (N : ℕ) (x : ℝ)
    (hx : x∈Icc (0:ℝ) 1) (hI : Irrational x) :
    sigmaFull s t x ≤ ENNReal.ofReal (sigmaPrefix s t N x) + proxyRest s t N x := by
  rw [sigmaFull_eq_rational s t x hI, sigmaPrefix, proxyRest,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sigmaByRational_nonneg _ _ _ _)]
  classical
  let a (r : ℚ) : ℝ≥0∞ := if r ∈ prefixRationalPoles N then
    ENNReal.ofReal (sigmaByRational s t x r) else 0
  have ha : (∑' r, a r) = ∑ r ∈ prefixRationalPoles N, ENNReal.ofReal (sigmaByRational s t x r) := by
    rw [tsum_eq_sum (f := a) (s := prefixRationalPoles N) (fun r hr => if_neg hr)]
    exact Finset.sum_congr rfl (fun r hr => if_pos hr)
  rw [← ha, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro r
  by_cases h : r ∈ prefixRationalPoles N
  · simp only [a, if_pos h,le_self_add]
  · by_cases hr : r ∈ Icc (0:ℚ) 1
    · have hden : N < r.den := lt_of_not_ge (fun hn => h ((prefixRationalPoles_mem N r).2 ⟨hr,hn⟩))
      simp only [a,if_neg h,zero_add,proxyRestTerm,if_pos (And.intro hr hden)]
      exact ENNReal.ofReal_le_ofReal (sigmaByRational_upper s ht x hI r)
    · have hnot : ¬∃ j, x.convergent j = r := by
        rintro ⟨j,rfl⟩
        exact hr (cf_convergent_mem_unit x (open_unit_of_irrational hx hI) j)
      rw [sigmaByRational_zero s t x r hnot,ENNReal.ofReal_zero]
      exact zero_le _

noncomputable def scaledSigmaPrefixTail (s t : ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  u^(1/t) * (sineIntervalMeasure {x | u < sigmaPrefix s t N x}).toReal

noncomputable def scaledSigmaTail (s t u : ℝ) : ℝ :=
  u^(1/t) * (sineIntervalMeasure {x | ENNReal.ofReal u < sigmaFull s t x}).toReal

theorem sigma_prefix_tail (s : ℝ) {t : ℝ} (ht : 0<t) (N : ℕ) :
    Tendsto (scaledSigmaPrefixTail s t N) atTop (𝓝 (proxyConstant s t N)) := by
  have hlow := proxy_prefix_tail s ht lowerCutoff N
  have hhigh := proxy_prefix_tail s ht (fun _ => 0) N
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    apply mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (interval_measure_ne_top _)
      (interval_measure_mono_irr ?_)) (Real.rpow_nonneg hu _)
    intro x hx hI h
    exact (show u < proxyPrefix s t lowerCutoff N x from h).trans_le
      (Finset.sum_le_sum fun r _ => sigmaByRational_lower s ht x hI r)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    apply mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (interval_measure_ne_top _)
      (interval_measure_mono_irr ?_)) (Real.rpow_nonneg hu _)
    intro x hx hI h
    exact (show u < sigmaPrefix s t N x from h).trans_le
      (Finset.sum_le_sum fun r _ => sigmaByRational_upper s ht x hI r)

#print axioms proxyConstant_tendsto
#print axioms sigmaFull_le_prefix_add_proxyRest
#print axioms sigma_prefix_tail

noncomputable def sigmaRestConstant (s t : ℝ) (N : ℕ) : ℝ :=
  (1/(1-1/t)) * proxyMassReal (s/t) N

theorem scaled_proxy_remainder_le {s t : ℝ} (ht : 1 < t) (hst : t < s)
    (N : ℕ) {v : ℝ} (hv : 0 < v) :
    v^(1/t) * (sineIntervalMeasure {x | ENNReal.ofReal v < proxyRest s t N x}).toReal ≤
      sigmaRestConstant s t N := by
  have ht0 := zero_lt_one.trans ht
  have hp : (1:ℝ)/t < 1 := (div_lt_iff₀ ht0).2 (by simpa using ht)
  have h1 : 0 ≤ (1:ℝ)/(1-1/t) := one_div_nonneg.mpr (sub_nonneg.mpr hp.le)
  have h2 : 0 ≤ proxyMassReal (s/t) N := by
    unfold proxyMassReal
    apply tsum_nonneg
    intro r
    by_cases hd : N < r.den
    · by_cases hr : r ∈ Icc (0:ℚ) 1
      · simp only [proxyMassWeight,if_pos hd,if_pos hr]; positivity
      · simp only [proxyMassWeight,if_pos hd,if_neg hr,le_rfl]
    · simp only [if_neg hd,le_rfl]
  have hr := proxy_rest_tail_le ht hst N hv
  have htop : ENNReal.ofReal (1/(1-1/t)) * ENNReal.ofReal (proxyMassReal (s/t) N) *
      ENNReal.ofReal (v^(-(1/t))) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hh := ENNReal.toReal_mono htop hr
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hv.le _)] at hh
  calc
    _ ≤ v^(1/t) * ((1 / (1 - 1/t)) * proxyMassReal (s/t) N * v^(-(1/t))) :=
      mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hv.le _)
    _ = _ := by
      rw [sigmaRestConstant, Real.rpow_neg hv.le]
      calc
        _ = (1 / (1 - 1 / t)) * proxyMassReal (s/t) N *
            (v ^ (1/t) * (v ^ (1/t))⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos hv _).ne',mul_one]

theorem scaledSigmaTail_le_split {s t η u : ℝ} (ht : 1 < t) (hst : t < s)
    (hη : 0 < η) (hη1 : η < 1) (N : ℕ) (hu : 0 < u) :
    scaledSigmaTail s t u ≤
      (1-η)^(-(1/t)) * scaledSigmaPrefixTail s t N ((1-η)*u) +
      η^(-(1/t)) * sigmaRestConstant s t N := by
  let A : Set ℝ := {x | (1-η)*u < sigmaPrefix s t N x}
  let R : Set ℝ := {x | ENNReal.ofReal (η*u) < proxyRest s t N x}
  have hA0 : 0 ≤ (1-η)*u := mul_nonneg (sub_nonneg.mpr hη1.le) hu.le
  have hR0 : 0 < η*u := mul_pos hη hu
  have hun : sineIntervalMeasure {x | ENNReal.ofReal u < sigmaFull s t x} ≤
      sineIntervalMeasure (A ∪ R) := by
    apply interval_measure_mono_irr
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
      ⟨interval_measure_ne_top A,interval_measure_ne_top R⟩)
    (hun.trans (measure_union_le A R))
  rw [ENNReal.toReal_add (interval_measure_ne_top A) (interval_measure_ne_top R)] at hmul
  have hscale (a : ℝ) (ha : 0 < a) : u^(1/t) = a^(-(1/t)) * (a*u)^(1/t) := by
    rw [Real.mul_rpow ha.le hu.le,Real.rpow_neg ha.le]
    field_simp [(Real.rpow_pos_of_pos ha (1/t)).ne']
  calc
    _ ≤ u^(1/t) * ((sineIntervalMeasure A).toReal + (sineIntervalMeasure R).toReal) :=
      mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hu.le _)
    _ = (1-η)^(-(1/t)) * scaledSigmaPrefixTail s t N ((1-η)*u) +
        η^(-(1/t)) * ((η*u)^(1/t) * (sineIntervalMeasure R).toReal) := by
      rw [mul_add]
      congr 1
      · rw [scaledSigmaPrefixTail, ← mul_assoc, ← hscale (1-η) (sub_pos.mpr hη1)]
      · rw [← mul_assoc, ← hscale η hη]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left
      (scaled_proxy_remainder_le ht hst N hR0) (Real.rpow_nonneg hη.le _)) _

/-- For Dan's continued-fraction observable Σ_{s,t}, the exact normalized
upper-tail limit under Lebesgue sampling is twice the totient Dirichlet series.
The summation starts at convergent index zero, as in Dan, Prop. 3.1. -/
theorem sigma_infinite_tail_totient {s t : ℝ} (ht : 1 < t) (hst : t < s) :
    Tendsto (scaledSigmaTail s t) atTop (𝓝 (2*totientPoleSeries (s/t))) := by
  have ht0 := zero_lt_one.trans ht
  have hp : 1 < s/t := (lt_div_iff₀ ht0).2 (by simpa using hst)
  have hE : Tendsto (sigmaRestConstant s t) atTop (𝓝 0) := by
    change Tendsto (fun N => (1/(1-1/t))*proxyMassReal (s/t) N) atTop (𝓝 0)
    simpa only [mul_zero] using (proxyMassReal_tendsto_zero hp).const_mul (1/(1-1/t))
  have hB : Tendsto (fun η : ℝ => (1-η)^(-(1/t))) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have hK : ContinuousAt (fun η : ℝ => 1-η) (0:ℝ) := by fun_prop
    have h := (hK.rpow_const (p := -(1/t)) (Or.inl (by norm_num))).tendsto
    simpa using h.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  apply tail_transfer (scaledSigmaTail s t) (scaledSigmaPrefixTail s t)
    (proxyConstant s t) (sigmaRestConstant s t) _ (fun η => (1-η)^(-(1/t)))
    (fun η => η^(-(1/t))) (sigma_prefix_tail s ht0) (proxyConstant_tendsto hp) hE hB
  · intro N
    filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    apply mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (interval_measure_ne_top _)
      (interval_measure_mono_irr ?_)) (Real.rpow_nonneg hu _)
    intro x _ hI hx
    have hf : 0 < sigmaPrefix s t N x := lt_of_le_of_lt hu hx
    exact ((ENNReal.ofReal_lt_ofReal_iff hf).2 hx).trans_le (sigmaPrefix_le_full_of_irr s t N x hI)
  · intro η hη hη1 N
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu using scaledSigmaTail_le_split ht hst hη hη1 N hu

#print axioms sigma_infinite_tail_totient
end FlintHills
