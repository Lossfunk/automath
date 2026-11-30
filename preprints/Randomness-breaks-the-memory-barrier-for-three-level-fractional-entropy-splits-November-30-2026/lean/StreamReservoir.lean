import ThreeValues

namespace FractionalSplits.Randomized
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section
variable {I : Type*} [DecidableEq I]

/-- A choice at tick t comes from a private independent random draw for this
reservoir, and is true with probability 1/t when t > 0. -/
def scanReservoir (flip : ℕ → Bool) : List I → Option (I × ℕ)
  | [] => none
  | a::xs => some <| match scanReservoir flip xs with
    | none => (a,0)
    | some state => advance a state (flip (xs.length+1))

/-- For analysis only: replay the same decisions and record the position. -/
def replay (flip : ℕ → Bool) : (xs : List I) → 0 < xs.length → Fin xs.length
  | [], h => False.elim (by simp at h)
  | a::xs, _ =>
    if h : 0 < xs.length then
      nextPosition (replay flip xs h) (flip (xs.length+1))
    else (0 : Fin (xs.length+1))

@[simp] theorem scanned_record (flip : ℕ → Bool) (xs : List I) (h : 0 < xs.length) :
    scanReservoir flip xs = some (recordAt xs (replay flip xs h)) := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    cases xs with
    | nil =>
      have hz : replay flip [a] h = (0 : Fin 1) := by
        apply Fin.ext
        have hp := (replay flip [a] h).isLt
        change (replay flip [a] h).val < 1 at hp
        change (replay flip [a] h).val = 0
        omega
      rw [hz]
      rfl
    | cons b tl =>
      have hpos : 0 < (b::tl).length := by simp
      have hi := ih hpos
      have hr : replay flip (a :: b :: tl) h =
          nextPosition (replay flip (b::tl) hpos) (flip ((b::tl).length+1)) := by
        rw [replay, dif_pos hpos]
      rw [scanReservoir, hi, hr]
      exact congrArg some (advance_correct _ _ _ _)


/-- This is the online implementation: increment the shared leaf tick and
update a bounded record with the new label and a single random decision. -/
def stepReservoir (flip : ℕ → Bool) (st : ℕ × Option (I × ℕ)) (a : I) :
    ℕ × Option (I × ℕ) :=
  let new := match st.2 with
    | none => (a,0)
    | some state => advance a state (flip (st.1+1))
  (st.1+1, some new)

theorem one_pass_reservoir (flip : ℕ → Bool) (xs : List I) :
    xs.reverse.foldl (stepReservoir flip) (0,none) = (xs.length, scanReservoir flip xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.reverse_cons, List.foldl_append, ih]
    rfl

theorem reservoir_counter_bound (flip : ℕ → Bool) (xs : List I) (a : I) (r : ℕ)
    (he : scanReservoir flip xs = some (a,r)) : r < xs.length := by
  have h0 : 0 < xs.length := by
    cases xs <;> simp_all [scanReservoir]
  rw [scanned_record flip xs h0] at he
  have hr : (recordAt xs (replay flip xs h0)).2 = r := congrArg Prod.snd (Option.some.inj he)
  rw [← hr]
  exact ((rankAt xs (replay flip xs h0)).2.isLt).trans_le (List.count_le_length ..)

def streamingLeaf {Ω : Type*} (xs : List I) (k : ℕ)
    (flip : Fin k → ℕ → Ω → Bool) (ω : Ω) : ℝ :=
  (k:ℝ)⁻¹ * ∑ j, match scanReservoir (fun t => flip j t ω) xs with
    | none => 0
    | some (_,r) => suffixSample xs.length r

lemma streamingLeaf_eq {Ω : Type*} (xs : List I) (k : ℕ)
    (flip : Fin k → ℕ → Ω → Bool) (ω : Ω) :
    streamingLeaf xs k flip ω =
    leafEstimate xs k (fun h j ω => replay (fun t => flip j t ω) xs h) ω := by
  by_cases h : 0 < xs.length
  · simp only [streamingLeaf,leafEstimate,dif_pos h,estimatedLeaf]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [scanned_record _ _ h]

  · have hz : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
    subst xs
    simp [streamingLeaf,leafEstimate,scanReservoir]

/-- Probability guarantee for the actual suffix-count implementation;
the hypotheses are the uniform, pairwise-independent index laws. -/
theorem streaming_cut_failure {Ω : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ys : List (Fin 3 × I))
    {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    (hBudget : 48*(1+2*Real.log ys.length) ≤ (k:ℝ)*ε^2)
    (flip : Bool → Bool → Fin k → ℕ → Ω → Bool)
    (hm : ∀ c b h j, Measurable (fun ω => replay (fun t => flip c b j t ω) (leaf ys c b) h))
    (hd : ∀ c b h j, Measure.map (fun ω => replay (fun t => flip c b j t ω)
      (leaf ys c b) h) μ = uniformPosition (leaf ys c b).length)
    (hi : ∀ c b h, Pairwise (fun i j => IndepFun (fun ω => replay (fun t => flip c b i t ω)
      (leaf ys c b) h) (fun ω => replay (fun t => flip c b j t ω) (leaf ys c b) h) μ)) :
    let loss := fun c => mix (leftWeight ys c) (exactLeaf (leaf ys c false)) (exactLeaf (leaf ys c true))
    let choice := fun ω => argmin2 (fun c => mix (leftWeight ys c)
      (streamingLeaf (leaf ys c false) k (flip c false) ω)
      (streamingLeaf (leaf ys c true) k (flip c true) ω))
    μ {ω | ∃ c, loss c + ε < loss (choice ω)} ≤ 1/3 := by
  simp only [streamingLeaf_eq]
  exact three_value_failure μ ys hk hε hBudget
    (fun c b h j ω => replay (fun t => flip c b j t ω) (leaf ys c b) h) hm hd hi

#print axioms scanned_record
#print axioms one_pass_reservoir
#print axioms reservoir_counter_bound
#print axioms streaming_cut_failure
end
end FractionalSplits.Randomized
