import Final

open Finset
open scoped BigOperators
namespace Unshardable
variable {F : Type*} [Field F] [Fintype F]

theorem survival_curve_converse {A : Type*} [Fintype A] (k r t a : ℕ)
    (hA : 1<Fintype.card A) (C : (Fin k → A) → Fin (k+r) → A)
    (hC : LocalityTwo C) (ha : 1≤a) (har : a≤r)
    (ht : t≤balancedTop (k+r) r a) :
    ∃ T, T.card=t ∧ t≤(determined C T).card+a := by
  apply locality_two_survival_witness C hA hC t a ha
  · simp [show k+r-k=r by omega,har]
  · simpa [show k+r-k=r by omega] using ht

/-- One and the same large-field MDS code minimizes the worst-case number of
determined message coordinates at every survival size less than k. -/
theorem exact_survival_curve (k r : ℕ) (hk : 2≤k) (hr : 0<r)
    (hq : requestCount (k+r) k<Fintype.card F) :
    ∃ C : (Input k r → F) →ₗ[F] (Block k r → F),
      LocalityTwo C ∧ MDS C ∧
      ∀ t a : ℕ, 0<t → t<k → 1≤a → a≤r →
        t≤balancedTop (k+r) r a → balancedTop (k+r) r (a-1)<t →
        (∀ T : Finset (Block k r), T.card=t → (determined C T).card+a≤t) ∧
        (∃ T : Finset (Block k r), T.card=t ∧ (determined C T).card+a=t) := by
  classical
  let g := groupOf k r
  have hcard : Fintype.card (Input k r)=k := card_input k r hr
  have hOut : Fintype.card (Block k r)=k+r := card_output k r hr
  have hgq : requestCount (Fintype.card (Groups r)+Fintype.card (Input k r))
      (Fintype.card (Input k r)) < Fintype.card F := by
    simpa [hcard,Nat.add_comm] using hq
  obtain ⟨x,hfull,hsmall⟩ := anchors_for_all_sets (F:=F) g (by omega) hgq
  let C := encodeLinear g x
  have hl : LocalityTwo C := by
    intro i
    let T : Finset (Block k r) := {Sum.inl i.1,Sum.inr i}
    refine ⟨T,by simp [T,Finset.card_pair],?_⟩
    change Determines (encode g x) T i
    rw [decode_span]
    apply difference_le_survival g x T
    rw [basis_mem_differences_iff]
    simp [T,g,groupOf]
  have hm : MDS C := by
    intro T hT i
    obtain ⟨U,hUT,hU⟩ := Finset.exists_subset_card_eq hT
    apply determines_mono C hUT
    change Determines (encode g x) U i
    rw [decode_span,hfull U hU]
    exact Submodule.mem_top
  have hall (T : Finset (Block k r)) (hT : T.card<k) :
      determined C T = paired k r T := by
    ext i
    rw [mem_determined]
    change Determines (encode g x) T i ↔ _
    constructor
    · intro hd
      by_contra hn
      have hm : ¬(Sum.inr i∈T ∧ Sum.inl i.1∈T) := by simpa [paired] using hn
      obtain ⟨w,hw,hp⟩ : ∃ w : Block k r, w∉T ∧ (w=Sum.inr i ∨ w=Sum.inl i.1) := by
        by_cases h : Sum.inr i∈T
        · exact ⟨Sum.inl i.1,fun H => hm ⟨h,H⟩,Or.inr rfl⟩
        · exact ⟨Sum.inr i,h,Or.inl rfl⟩
      let U := (Finset.univ : Finset (Block k r)).erase w
      have hTU : T ⊆ U := by
        intro z hz
        exact Finset.mem_erase.mpr ⟨fun H => hw (H ▸ hz),Finset.mem_univ _⟩
      have hU : U.card=k+r-1 := by rw [show U=Finset.univ.erase w from rfl,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,hOut]
      obtain ⟨J,hTJ,hJU,hjc⟩ := Finset.exists_subsuperset_card_eq hTU
        (show T.card≤k-1 by omega) (show k-1≤U.card by omega)
      have Hj := determines_mono (encode g x) hTJ i hd
      rw [decode_span, hsmall J (by omega) i, basis_mem_differences_iff] at Hj
      have hbad : w∈J := by rcases hp with rfl|rfl; exact Hj.1; exact Hj.2
      exact (Finset.mem_erase.mp (hJU hbad)).1 rfl
    · intro h
      rw [decode_span]
      apply difference_le_survival g x T
      rw [basis_mem_differences_iff]
      simpa [paired,g,groupOf] using h
  refine ⟨C,hl,hm,?_⟩
  intro t a htt htk ha har ht hprev
  have hbd (T : Finset (Block k r)) (hT : T.card=t) : (determined C T).card+a≤t := by
    rw [hall T (by omega)]
    exact paired_curve_bound k r t a hr ha hprev T hT
  refine ⟨hbd,?_⟩
  obtain ⟨T,hT,hgain⟩ := locality_two_survival_witness C Fintype.one_lt_card hl t a ha
    (by rw [hcard,hOut]; omega)
    (by rw [hcard,hOut,show k+r-k=r by omega]; exact ht)
  exact ⟨T,hT,le_antisymm (hbd T hT) hgain⟩

#print axioms survival_curve_converse
#print axioms exact_survival_curve
end Unshardable
