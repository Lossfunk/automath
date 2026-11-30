import ChooseCut
import Reservoir

namespace FractionalSplits.Randomized
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

def uniformPosition (n : ℕ) : Measure (Fin n) :=
  ENNReal.ofReal ((n:ℝ)⁻¹) • Measure.count

lemma rankAt_uniform {I : Type*} [Fintype I] [DecidableEq I] (xs : List I) :
    Measure.map (rankAt xs) (uniformPosition xs.length) = uniformRanks (hist xs) xs.length := by
  let e := rankEquiv xs
  have he : (e : Fin xs.length → Ranks (hist xs)) = rankAt xs := rfl
  have hm : Measurable e := measurable_of_finite _
  apply Measure.ext_of_singleton
  intro r
  rw [← he, Measure.map_apply hm (measurableSet_singleton _)]
  have hx : e ⁻¹' {r} = {e.symm r} := by
    ext i
    simp [Equiv.eq_symm_apply]
  rw [hx]
  simp [uniformPosition,uniformRanks,Measure.smul_apply, Measure.count_singleton]

/-- Known feature alphabet with two nontrivial cuts: after levels 0 and 1.
The list stores the stream newest first. -/
def leaf {I : Type*} (ys : List (Fin 3 × I)) (cut side : Bool) : List I :=
  ys.filterMap fun (x,l) => if decide (x.val ≤ (if cut then 1 else 0)) != side then some l else none

def leftWeight {I : Type*} (ys : List (Fin 3 × I)) (c : Bool) : ℝ :=
  (leaf ys c false).length / (ys.length:ℝ)

lemma leftWeight_le {I : Type*} (ys : List (Fin 3 × I)) (c : Bool) : leftWeight ys c ≤ 1 := by
  by_cases h : ys = []
  · simp [h,leftWeight,leaf]
  · apply (div_le_one (Nat.cast_pos.mpr (List.length_pos_iff.mpr h))).mpr
    exact_mod_cast List.length_filterMap_le _ ys

def exactLeaf {I : Type*} [Fintype I] [DecidableEq I] (xs : List I) : ℝ :=
  empiricalScore (hist xs) xs.length

def estimatedLeaf {Ω I : Type*} [DecidableEq I] (xs : List I) (k : ℕ)
    (pos : Fin k → Ω → Fin xs.length) (ω : Ω) : ℝ :=
  (k:ℝ)⁻¹ * ∑ j, suffixSample xs.length (recordAt xs (pos j ω)).2

/-- One output record contains the label, suffix count, and a shared length.
On an empty leaf there are no records and its score is zero. -/
def leafEstimate {Ω I : Type*} [DecidableEq I] (xs : List I) (k : ℕ)
    (pos : 0 < xs.length → Fin k → Ω → Fin xs.length) (ω : Ω) : ℝ :=
  if h : 0 < xs.length then estimatedLeaf xs k (pos h) ω else 0

theorem three_value_failure {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ys : List (Fin 3 × I))
    {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    (hBudget : 48*(1+2*Real.log ys.length) ≤ (k:ℝ)*ε^2)
    (pos : ∀ c b, 0 < (leaf ys c b).length →
      Fin k → Ω → Fin (leaf ys c b).length)
    (hm : ∀ c b h j, Measurable (pos c b h j))
    (hd : ∀ c b h j, Measure.map (pos c b h j) μ = uniformPosition (leaf ys c b).length)
    (hi : ∀ c b h, Pairwise (fun i j => IndepFun (pos c b h i) (pos c b h j) μ)) :
    let loss := fun c => mix (leftWeight ys c) (exactLeaf (leaf ys c false)) (exactLeaf (leaf ys c true))
    let choice := fun ω => argmin2 (fun c => mix (leftWeight ys c)
        (leafEstimate (leaf ys c false) k (pos c false) ω)
        (leafEstimate (leaf ys c true) k (pos c true) ω))
    μ {ω | ∃ c, loss c + ε < loss (choice ω)} ≤ 1/3 := by
  let a := ε/2
  have ha : 0 < a := by dsimp [a]; positivity
  have hnorm : 2*a = ε := by dsimp [a]; ring
  rw [← hnorm]
  apply two_cut_failure μ (leftWeight ys) (fun c => by unfold leftWeight; positivity)
    (leftWeight_le ys) (fun c b => exactLeaf (leaf ys c b))
    (fun c b => leafEstimate (leaf ys c b) k (pos c b))
  intro c b
  let xs := leaf ys c b
  by_cases w : 0 < xs.length
  · have hbound := randomized_leaf_bad μ hk (hist xs) w (histogram_total xs)
      (fun j ω => rankAt xs (pos c b w j ω))
      (fun j => (measurable_of_finite _).comp (hm c b w j))
      (fun j => by
        change Measure.map (rankAt xs ∘ pos c b w j) μ = uniformRanks (hist xs) xs.length
        rw [← Measure.map_map (measurable_of_finite _) (hm c b w j),
          hd c b w j, rankAt_uniform])
      (fun _ _ hij => (hi c b w hij).comp (measurable_of_finite _) (measurable_of_finite _)) ha
    change μ {ω | a ≤ |leafEstimate xs k (pos c b) ω - exactLeaf xs|} ≤ _
    simp only [leafEstimate, dif_pos w, estimatedLeaf, recordAt, exactLeaf]
    refine hbound.trans ?_
    have hs : xs.length ≤ ys.length := by
      exact List.length_filterMap_le _ ys
    have hm' : (0:ℝ) < xs.length := by exact_mod_cast w
    have hs' : (xs.length:ℝ) ≤ ys.length := by exact_mod_cast hs
    have hlog := Real.log_le_log hm' hs'
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have hden : 0 < (k:ℝ)*a^2 := by positivity
    have hreal : (1+2*Real.log xs.length)/((k:ℝ)*a^2) ≤ 1/12 := by
      apply (div_le_iff₀ hden).mpr
      dsimp [a]
      nlinarith only [hlog,hBudget]
    exact (ENNReal.ofReal_le_ofReal hreal).trans (by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num)
  · have hz : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos w)
    change μ {ω | a ≤ |leafEstimate xs k (pos c b) ω - exactLeaf xs|} ≤ _
    simp only [leafEstimate, dif_neg w]
    have hE : exactLeaf xs = 0 := by simp [hz,exactLeaf,empiricalScore,hist,score]
    rw [hE,sub_zero,abs_zero]
    have hset : {ω : Ω | a ≤ 0} = ∅ := by ext ω; simp [not_le_of_gt ha]
    rw [hset, measure_empty]
    positivity

#print axioms rankAt_uniform
#print axioms three_value_failure
end
end FractionalSplits.Randomized
