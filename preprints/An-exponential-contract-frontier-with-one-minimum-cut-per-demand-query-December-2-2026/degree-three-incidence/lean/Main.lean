import Size
import Mathlib.Data.Fintype.BigOperators

namespace BipartiteContracts.Model
variable {n : ℕ}

def witnessLine (x : Fin n → Bool) : ℚ × ℚ :=
  (reward (family n) (diagonal x), expense (family n) (diagonal x))

theorem witnessLine_injective (n : ℕ) : Function.Injective (@witnessLine n) := by
  intro x y he
  by_contra hn
  have hyx : diagonal y ≠ diagonal x := fun h => hn ((congrArg Prod.fst h).symm)
  have h := all_diagonal_strict x (diagonal y) hyx
  have hr := congrArg Prod.fst he
  have hc := congrArg Prod.snd he
  change reward (family n) (diagonal x) = reward (family n) (diagonal y) at hr
  change expense (family n) (diagonal x) = expense (family n) (diagonal y) at hc
  unfold utility at h
  rw [hr,hc] at h
  exact (lt_irrefl _ h)

noncomputable def lines (n : ℕ) : Finset (ℚ × ℚ) :=
  Finset.univ.map ⟨witnessLine,witnessLine_injective n⟩

theorem card_lines (n : ℕ) : (lines n).card = 2^n := by
  classical
  simp [lines,Fintype.card_fun]

theorem line_witness {l : ℚ × ℚ} (hl : l ∈ lines n) :
    ∃ x : Fin n → Bool, (reward (family n) (diagonal x), expense (family n) (diagonal x)) = l ∧
      (2<time x ∧ time x<3) ∧ strictWinner (family n) (time x) (diagonal x) := by
  obtain ⟨x,_,hx⟩ := Finset.mem_map.mp hl
  exact ⟨x,hx,time_open x,all_diagonal_strict x⟩

theorem witnessCut_injective (n : ℕ) :
    Function.Injective (fun x : Fin n → Bool => cutState (diagonal x)) := by
  intro x y he
  have hh := congrArg cutState he
  simpa only [cutState_twice] using congrArg Prod.fst (show diagonal x = diagonal y by
    simpa only [cutState_twice] using hh)

/-- All three actual presentations of the same phenomenon, plus integral encoding
and a distinct-line count. The min-cut functions are actual crossing-capacity sums. -/
theorem compact_exponential_family (n : ℕ) :
    (family n).Valid ∧ (family n).NaturalData ∧ (lines n).card = 2^n ∧
    (2*(family n).mass + 1 ≤ (27:ℚ)^n ∧ (family n).totalReward ≤ 3*(27:ℚ)^n) ∧
    ∀ x : Fin n → Bool, (2<time x ∧ time x<3) ∧
      strictWinner (family n) (time x) (diagonal x) ∧
      ∀ s ≠ cutState (diagonal x),
        unorientedCut (family n) (time x) (cutState (diagonal x)) <
          unorientedCut (family n) (time x) s := by
  exact ⟨family_valid n,size_integral n,card_lines n,size_bound n,fun x =>
    ⟨time_open x,all_diagonal_strict x,exponential_undirected_cuts n x⟩⟩

end BipartiteContracts.Model
#print axioms BipartiteContracts.Model.compact_exponential_family
#print axioms BipartiteContracts.Model.card_lines
#print axioms BipartiteContracts.Model.witnessLine_injective
