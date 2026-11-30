import StreamReservoir

namespace FractionalSplits.Randomized
open MeasureTheory ProbabilityTheory
open scoped ENNReal

lemma uniformPosition_singleton {n : ℕ} (i : Fin n) :
    uniformPosition n {i} = ENNReal.ofReal ((n:ℝ)⁻¹) := by
  simp [uniformPosition,Measure.smul_apply,Measure.count_singleton]

theorem nextPosition_uniform {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (hn : 0 < n) (p : Ω → Fin n) (hp : Measurable p)
    (hplaw : Measure.map p μ = uniformPosition n)
    (f : Ω → Bool) (hf : Measurable f)
    (hf₁ : μ (f ⁻¹' {true}) = ENNReal.ofReal (((n:ℝ)+1)⁻¹))
    (hf₀ : μ (f ⁻¹' {false}) = ENNReal.ofReal (1-((n:ℝ)+1)⁻¹))
    (hind : IndepFun f p μ) :
    Measure.map (fun ω => nextPosition (p ω) (f ω)) μ = uniformPosition (n+1) := by
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  have hnon : 0 ≤ 1 - ((n:ℝ)+1)⁻¹ := by
    rw [sub_nonneg,inv_le_one₀ (by positivity)]
    linarith
  have hm : Measurable (fun ω => nextPosition (p ω) (f ω)) :=
    (measurable_of_finite (fun v : Fin n × Bool => nextPosition v.1 v.2)).comp (hp.prodMk hf)
  apply Measure.ext_of_singleton
  intro j
  rw [Measure.map_apply hm (measurableSet_singleton j),uniformPosition_singleton]
  push_cast
  refine Fin.cases ?_ (fun i => ?_) j
  · have he :
        (fun ω => nextPosition (p ω) (f ω)) ⁻¹' {(0 : Fin (n+1))} = f ⁻¹' {true} := by
      ext ω
      cases h : f ω <;> simp [nextPosition,h,Fin.succ_ne_zero]
    rw [he,hf₁]
  · have he :
        (fun ω => nextPosition (p ω) (f ω)) ⁻¹' {i.succ} = f ⁻¹' {false} ∩ p ⁻¹' {i} := by
      ext ω
      cases h : f ω <;> simp [nextPosition,h,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero i)]
    have hmap := congrArg (fun m : Measure (Fin n) => m {i}) hplaw
    change (Measure.map p μ) {i} = uniformPosition n {i} at hmap
    rw [Measure.map_apply hp (measurableSet_singleton i),uniformPosition_singleton] at hmap
    rw [he, hind.measure_inter_preimage_eq_mul {false} {i} (measurableSet_singleton false)
      (measurableSet_singleton i), hf₀,hmap, ← ENNReal.ofReal_mul hnon]
    congr 1
    field_simp [hpos.ne', (show (n:ℝ)+1 ≠ 0 by positivity)] <;> ring


theorem replay_measurable {I : Type*} [DecidableEq I] (xs : List I) (h : 0 < xs.length) :
    Measurable (fun f : ℕ → Bool => replay f xs h) := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases hs : 0 < xs.length
    · have he : (fun f : ℕ → Bool => replay f (a::xs) h) =
          (fun f => nextPosition (replay f xs hs) (f (xs.length+1))) := by
        funext f
        rw [replay,dif_pos hs]
      rw [he]
      exact (measurable_of_finite (fun p : Fin xs.length × Bool => nextPosition p.1 p.2)).comp
        ((ih hs).prodMk (measurable_pi_apply _))
    · have he : (fun f : ℕ → Bool => replay f (a::xs) h) =
          (fun _ => (0 : Fin (xs.length+1))) := by
        funext f
        rw [replay,dif_neg hs]
      rw [he]
      exact measurable_const

theorem replay_uniform {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℕ → Bool) (hf : Measurable f)
    (hprob₁ : ∀ t : ℕ, 1 < t → μ ((fun ω => f ω t) ⁻¹' {true}) = ENNReal.ofReal (t:ℝ)⁻¹)
    (hprob₀ : ∀ t : ℕ, 1 < t → μ ((fun ω => f ω t) ⁻¹' {false}) = ENNReal.ofReal (1-(t:ℝ)⁻¹))
    (hind : ∀ (xs : List I) (h : 0 < xs.length),
       IndepFun (fun ω => f ω (xs.length+1)) (fun ω => replay (f ω) xs h) μ)
    (xs : List I) (h : 0 < xs.length) :
    Measure.map (fun ω => replay (f ω) xs h) μ = uniformPosition xs.length := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases hw : 0 < xs.length
    · have he : (fun ω => replay (f ω) (a::xs) h) =
          (fun ω => nextPosition (replay (f ω) xs hw) (f ω (xs.length+1))) := by
        funext ω
        rw [replay,dif_pos hw]
      rw [he]
      apply nextPosition_uniform μ hw _ ((replay_measurable xs hw).comp hf) (ih hw) _ ((measurable_pi_apply _).comp hf)
      · simpa only [Nat.cast_succ] using hprob₁ (xs.length+1) (by omega)
      · simpa only [Nat.cast_succ] using hprob₀ (xs.length+1) (by omega)
      · exact hind xs hw
    · have hnil : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hw)
      subst xs
      apply Measure.ext_of_singleton
      intro j
      have hj : (j : ℕ) = 0 := by
        have ht := j.isLt
        change j.val < 1 at ht
        omega
      have he : (fun ω => replay (f ω) [a] h) = fun _ => j := by
        funext ω
        rw [replay,dif_neg (by simp : ¬0<([]:List I).length)]
        apply Fin.ext
        exact hj.symm
      rw [he, Measure.map_apply measurable_const (measurableSet_singleton _),uniformPosition_singleton]
      simp

#print axioms nextPosition_uniform
#print axioms replay_uniform
end FractionalSplits.Randomized
