import ReservoirLaw

namespace FractionalSplits.Randomized
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

theorem replay_congr {I : Type*} [DecidableEq I] (f g : ℕ → Bool)
    (xs : List I) (h : 0 < xs.length) (he : ∀ t ≤ xs.length, f t = g t) :
    replay f xs h = replay g xs h := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases hw : 0 < xs.length
    · simp only [replay, dif_pos hw]
      rw [he _ (by rfl : xs.length+1 ≤ (a::xs).length)]
      rw [ih hw (fun t ht => he t (ht.trans (Nat.le_succ _)))]
    · simp only [replay, dif_neg hw]

def history (n : ℕ) (f : ℕ → Bool) (j : Fin (n+1)) : Bool := f j.val

def extend (n : ℕ) (f : Fin (n+1) → Bool) (j : ℕ) : Bool :=
  if h : j < n+1 then f ⟨j,h⟩ else false

lemma extend_measurable (n : ℕ) : Measurable (extend n) :=
  measurable_of_finite _

lemma tick_indep_replay {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I]
    (μ : Measure Ω) (f : Ω → ℕ → Bool) (xs : List I) (h : 0 < xs.length)
    (hind : IndepFun (fun ω => f ω (xs.length+1)) (fun ω => history xs.length (f ω)) μ) :
    IndepFun (fun ω => f ω (xs.length+1)) (fun ω => replay (f ω) xs h) μ := by
  have he : (fun ω => replay (f ω) xs h) =
      ((fun g => replay g xs h) ∘ extend xs.length) ∘ (fun ω => history xs.length (f ω)) := by
    funext ω
    apply replay_congr
    intro t ht
    simp [Function.comp_def, extend,history, Nat.lt_succ_of_le ht]
  rw [he]
  exact hind.comp measurable_id ((replay_measurable xs h).comp (extend_measurable xs.length))

/-- Exact three-value success probability from independent online random
choices: coin t is independent of its earlier draws, with chance 1/t of
replacement. Replica sequences are pairwise independent within a leaf. -/
theorem three_value_streaming_upper {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ys : List (Fin 3 × I))
    {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    (hBudget : 48*(1+2*Real.log ys.length) ≤ (k:ℝ)*ε^2)
    (flip : Bool → Bool → Fin k → Ω → ℕ → Bool)
    (hm : ∀ c b j, Measurable (flip c b j))
    (hprob₁ : ∀ c b j (t : ℕ), 1 < t →
      μ ((fun ω => flip c b j ω t) ⁻¹' {true}) = ENNReal.ofReal (t:ℝ)⁻¹)
    (hprob₀ : ∀ c b j (t : ℕ), 1 < t →
      μ ((fun ω => flip c b j ω t) ⁻¹' {false}) = ENNReal.ofReal (1-(t:ℝ)⁻¹))
    (hTickInd : ∀ c b j (n : ℕ), 0 < n → IndepFun (fun ω => flip c b j ω (n+1))
      (fun ω => history n (flip c b j ω)) μ)
    (hReplicaInd : ∀ c b, Pairwise (fun i j => IndepFun (flip c b i) (flip c b j) μ)) :
    let loss := fun c => mix (leftWeight ys c) (exactLeaf (leaf ys c false)) (exactLeaf (leaf ys c true))
    let choice := fun ω => argmin2 (fun c => mix (leftWeight ys c)
      (streamingLeaf (leaf ys c false) k (fun j t ω => flip c false j ω t) ω)
      (streamingLeaf (leaf ys c true) k (fun j t ω => flip c true j ω t) ω))
    μ {ω | ∃ c, loss c + ε < loss (choice ω)} ≤ 1/3 := by
  apply streaming_cut_failure μ ys hk hε hBudget (fun c b j t ω => flip c b j ω t)
  · exact fun c b h j => (replay_measurable (leaf ys c b) h).comp (hm c b j)
  · intro c b h j
    exact replay_uniform μ (flip c b j) (hm c b j) (hprob₁ c b j) (hprob₀ c b j)
      (fun xs hxs => tick_indep_replay μ (flip c b j) xs hxs (hTickInd c b j _ hxs)) _ h
  · intro c b h i j hij
    exact (hReplicaInd c b hij).comp (replay_measurable (leaf ys c b) h) (replay_measurable (leaf ys c b) h)

#print axioms three_value_streaming_upper
end
end FractionalSplits.Randomized
