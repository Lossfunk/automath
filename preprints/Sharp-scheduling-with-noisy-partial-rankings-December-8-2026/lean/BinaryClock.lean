import BinaryDeletion
import BinaryRectangle

open Finset
open scoped BigOperators
namespace RankTransfer.NoisyOrdinal

def badClock (b : ℕ → Bool) (n : ℕ) (h : ℕ → ℕ) (i j : ℕ) : Prop :=
  b j = false ∧ 0<h i ∧ h i≤C b n ∧ C (removedBit b j) i < h i

noncomputable instance (b : ℕ → Bool) (n : ℕ) (h : ℕ → ℕ) (i j : ℕ) :
    Decidable (badClock b n h i j) := Classical.propDecidable _

lemma prefix_long_delete (b : ℕ → Bool) {j i : ℕ} (hl : b j=false) :
    C b i ≤ C (removedBit b j) i := by
  have he := deletion_count b j i
  by_cases h : j≤i
  · simp [hl,h] at he
    rw [he]
    exact C_mono b (by omega)
  · simp [h] at he
    rw [he]

lemma count_long (b : ℕ → Bool) (n : ℕ) :
    ((range n).filter (fun j => b j=false)).card = n-C b n := by
  have h1 : ((range n).filter (fun j => b j=true)).card=C b n := by
    unfold C
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  have h2 : ((range n).filter (fun j => ¬ b j=true)) =
      ((range n).filter (fun j => b j=false)) := by
    ext j
    cases h : b j <;> simp [h]
  have h := filter_card_add_filter_neg_card_eq_card (s := range n) (p := fun j => b j=true)
  rw [h1,h2,card_range] at h
  omega

theorem bad_clock_count (b : ℕ → Bool) (n K : ℕ) (h : ℕ → ℕ)
    (hK : K≤n)
    (hstep : ∀ i j, i≤j → j<K → 0<h i → h i+(j-i)≤h j)
    (hd : ∀ i<K, h i≤i ∧ (0<h i → n-h i≤6*(i+1-h i))) :
    (∑ i ∈ range K, ∑ j ∈ range n, if badClock b n h i j then (1:ℕ) else 0) ≤
      6*binInv b n := by
  classical
  let A := (range K).filter (fun i => 0<h i ∧ h i≤C b n ∧ C b i<h i)
  let E := (range K).filter (fun i => 0<h i ∧ h i≤C b n)
  let H := n-C b n
  have hA : (∑ i ∈ range K, ∑ j ∈ range n, if badClock b n h i j then (1:ℕ) else 0) ≤
      H*A.card := by
    calc
      _ ≤ ∑ i ∈ range K, if i∈A then H else 0 := by
        apply sum_le_sum
        intro i hi
        rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
        change ((range n).filter (fun j => badClock b n h i j)).card ≤ _
        by_cases ha : i∈A
        · rw [if_pos ha,show H=n-C b n from rfl,← count_long b n]
          exact card_le_card (fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.1⟩)
        · rw [if_neg ha]
          apply le_of_eq
          rw [card_eq_zero]
          ext j
          simp only [mem_filter,not_mem_empty,iff_false]
          rintro ⟨hj,hjbad⟩
          have hb := prefix_long_delete b (i := i) hjbad.1
          exact ha (mem_filter.mpr ⟨hi,hjbad.2.1,hjbad.2.2.1,hb.trans_lt hjbad.2.2.2⟩)
      _ = _ := by
        have he : ((range K).filter (fun i => i∈A))=A := by
          ext i
          simp only [mem_filter]
          exact and_iff_right_of_imp (fun hi => (mem_filter.mp hi).1)
        rw [←sum_filter,he,sum_const,nsmul_eq_mul,mul_comm]
        rfl
  apply hA.trans
  by_cases hE : E.Nonempty
  · let last := E.max' hE
    have hlast : last∈E := max'_mem _ _
    have hM (i : ℕ) (hi : i∈A) : i≤last := le_max' _ _ (mem_filter.mpr
      ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1,(mem_filter.mp hi).2.2.1⟩)
    apply count_by_last (P := last) hM
    intro i hi
    obtain ⟨hiK,hpos,hL,hbad⟩ := mem_filter.mp hi
    have hiK' := mem_range.mp hiK
    obtain ⟨h_i,hgap⟩ := hd _ hiK'
    have hlK := mem_range.mp (mem_filter.mp hlast).1
    have hp := hstep i last (hM i hi) hlK hpos
    have hLlast := (mem_filter.mp hlast).2.2
    have hs : last+1-i ≤ C b n-C b i := by omega
    have hg : i+1-h i≤i-C b i := by omega
    have hH : H≤6*(i+1-h i) := (Nat.sub_le_sub_left hL n).trans (hgap hpos)
    have hr := prefix_rectangle b (show i≤n by omega)
    exact (Nat.mul_le_mul_right _ hH).trans (by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul hg hs).trans hr))
  · have hA0 : A = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨i,hi⟩
      exact hE ⟨i,mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1,(mem_filter.mp hi).2.2.1⟩⟩
    simp [hA0]

#print axioms bad_clock_count
end RankTransfer.NoisyOrdinal
