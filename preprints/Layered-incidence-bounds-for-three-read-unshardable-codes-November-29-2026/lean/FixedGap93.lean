import GeneralThreeReads
import CubeProduct

open Finset
open scoped BigOperators

namespace Unshardable
set_option linter.unusedSectionVars false
variable {A M V : Type*} [Fintype A] [Fintype M] [Fintype V] [DecidableEq M] [DecidableEq V]

theorem locality_implies_length_at_least_dimension
    (C : (M → A) → V → A) (l : ℕ) (hA : 1 < Fintype.card A)
    (hLocal : Locality C l) : Fintype.card M ≤ Fintype.card V := by
  classical
  have hins : Function.Injective C := by
    intro x y hxy
    funext i
    obtain ⟨S, _, hS⟩ := hLocal i
    exact hS x y (fun j _ => congrFun hxy j)
  have hcard := Fintype.card_le_of_injective C hins
  simp only [Fintype.card_fun] at hcard
  by_contra hn
  have hh := lt_of_not_ge hn
  exact (not_le_of_gt (Nat.pow_lt_pow_right hA hh)) hcard

theorem square_code_gap_le_locality
    (C : (M → A) → V → A) (l s : ℕ)
    (hA : 1 < Fintype.card A) (hk : 0 < Fintype.card M)
    (hn : Fintype.card V = Fintype.card M)
    (hLocal : Locality C l) (hGap : GapAt C s) : s ≤ l := by
  classical
  choose S hs hS using hLocal
  have hv : ∃ v, degrees S v ≤ l := by
    by_contra! h
    have hb := degree_budget S l hs
    have hl := Finset.sum_le_sum (s := Finset.univ)
      (f := fun _ : V => l+1) (g := degrees S) (fun v _ => h v)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hn,
      Nat.mul_add, Nat.mul_one] at hl
    rw [Nat.mul_comm (Fintype.card M) l] at hl
    omega
  obtain ⟨v,hv⟩ := hv
  let E : Finset V := {v}
  let T := (Finset.univ : Finset V) \ E
  have hT : T.card = Fintype.card M - 1 := by simp [T,E,hn,Finset.card_sdiff]
  have hcap := determined_card_le C T hA
  have hg := hGap T (by omega)
  have hcov := Finset.card_le_card (not_determined_sub_affected C S hS E)
  rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ] at hcov
  change Fintype.card M - (determined C T).card ≤ _ at hcov
  have hdeg := affected_card_le S E
  simp [E] at hdeg
  exact hg.trans (hcov.trans (hdeg.trans hv))

theorem fixed_90_gap_eight_length_lower
    (C : (M → A) → V → A)
    (hA : 1 < Fintype.card A) (hk : Fintype.card M = 90)
    (hLocal : Locality C 3) (hGap : GapAt C 8) : 93 ≤ Fintype.card V := by
  have hv := locality_implies_length_at_least_dimension C 3 hA hLocal
  let r := Fintype.card V - Fintype.card M
  have hn : Fintype.card V = Fintype.card M + r := by dsimp [r]; omega
  by_cases hz : r=0
  · have H := square_code_gap_le_locality C 3 8 hA (by omega) (by omega) hLocal hGap
    omega
  by_cases hr : 3 ≤ r
  · omega
  · have H := near_full_gap C 3 r 8 (by omega) hLocal hn (by decide)
      (by omega) hA hGap
    have hh := (le_min_iff.mp H).2
    omega

#print axioms fixed_90_gap_eight_length_lower

section ConstantPadding
variable {W : Type*} [Fintype W] [DecidableEq W]

def padCode (C : (M → A) → V → A) (a : A) (b : M → A) : V ⊕ W → A :=
  Sum.elim (C b) (fun _ => a)

def oldPositions (T : Finset (V ⊕ W)) : Finset V :=
  Finset.univ.filter (fun i => Sum.inl i ∈ T)

theorem determines_pad_iff (C : (M → A) → V → A) (a : A)
    (T : Finset (V ⊕ W)) (i : M) :
    Determines (padCode C a) T i ↔ Determines C (oldPositions T) i := by
  constructor
  · intro h x y he
    apply h x y
    intro j hj
    cases j with
    | inl v => exact he v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
    | inr w => rfl
  · intro h x y he
    apply h x y
    intro j hj
    exact he (Sum.inl j) (Finset.mem_filter.mp hj).2

theorem padding_preserves (C : (M → A) → V → A) (a : A) (l s : ℕ)
    (hl : Locality C l) (hs : GapAt C s) :
    Locality (padCode (W := W) C a) l ∧ GapAt (padCode (W := W) C a) s := by
  constructor
  · intro i
    obtain ⟨S,hlen,hd⟩ := hl i
    let emb : V ↪ V ⊕ W := ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩
    refine ⟨S.map emb, by simpa using hlen, ?_⟩
    apply (determines_pad_iff C a (S.map emb) i).mpr
    apply determines_mono C _ i hd
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_map.mpr ⟨j,hj,rfl⟩⟩
  · intro T hT
    have heq : determined (padCode C a) T = determined C (oldPositions T) := by
      ext i
      simp only [mem_determined, determines_pad_iff]
    rw [heq] at hT ⊢
    exact hs (oldPositions T) hT

#print axioms padding_preserves
end ConstantPadding
end Unshardable
