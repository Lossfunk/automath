import BalancedLayout

open Finset
open scoped BigOperators
namespace Unshardable

def hubs (k r : ℕ) (T : Finset (Block k r)) : Finset (Groups r) :=
  Finset.univ.filter (fun j => Sum.inl j∈T)

def paired (k r : ℕ) (T : Finset (Block k r)) : Finset (Input k r) :=
  Finset.univ.filter (fun i => Sum.inr i∈T ∧ Sum.inl i.1∈T)

lemma paired_subset_slots (k r : ℕ) (T : Finset (Block k r)) :
    paired k r T ⊆ slots k r (hubs k r T) := by
  intro i hi
  simp [paired,slots,hubs] at hi ⊢
  exact hi.2

lemma paired_add_hubs_le (k r : ℕ) (T : Finset (Block k r)) :
    (paired k r T).card+(hubs k r T).card≤T.card := by
  let f : ((paired k r T) ⊕ (hubs k r T)) → T := fun s =>
    match s with
    | Sum.inl i => ⟨Sum.inr i.val, (Finset.mem_filter.mp i.property).2.1⟩
    | Sum.inr j => ⟨Sum.inl j.val, (Finset.mem_filter.mp j.property).2⟩
  have hi : Function.Injective f := by
    intro u v h
    have hh := congrArg Subtype.val h
    cases u <;> cases v <;> simp [f] at hh ⊢ <;> (apply Subtype.ext; exact hh)
  simpa using Fintype.card_le_of_injective f hi

lemma paired_curve_bound (k r t a : ℕ) (hr : 0<r) (ha : 1≤a)
    (hprev : balancedTop (k+r) r (a-1)<t)
    (T : Finset (Block k r)) (hT : T.card=t) :
    (paired k r T).card+a≤t := by
  let h := (hubs k r T).card
  by_cases H : a≤h
  · have hd := paired_add_hubs_le k r T
    change (paired k r T).card+h≤T.card at hd
    omega
  · have hp := Finset.card_le_card (paired_subset_slots k r T)
    have hslots := slots_upper k r hr (hubs k r T)
    change _ ≤ h*(k/r)+min h (k%r) at hslots
    have hm : h*(k/r)+min h (k%r) ≤ (a-1)*(k/r)+min (a-1) (k%r) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
        (min_le_min_right _ (by omega))
    rw [balanced_at_rate k r (a-1) hr] at hprev
    omega

lemma paired_bound (k r a : ℕ) (hr : 0<r) (ha : 1≤a)
    (hprev : balancedTop (k+r) r (a-1)<k-1)
    (T : Finset (Block k r)) (hT : T.card=k-1) :
    (paired k r T).card+a+1≤k := by
  have h := paired_curve_bound k r (k-1) a hr ha hprev T hT
  omega

variable {F : Type*} [Field F] [Fintype F]

/-- Every set of at least the message length determines all symbols. -/
def MDS {M V : Type*} [Fintype M] (C : (M → F) → V → F) : Prop :=
  ∀ T : Finset V, Fintype.card M≤T.card → ∀ i : M, Determines C T i

noncomputable def encodeLinear {M G : Type*} [Fintype M] [DecidableEq M]
    (g : M → G) (a : G → M → F) : (M → F) →ₗ[F] (G⊕M → F) where
  toFun := encode g a
  map_add' x y := by
    funext w
    simp [encode, add_mul, Finset.sum_add_distrib]
  map_smul' z x := by
    funext w
    simp [encode, Finset.mul_sum, mul_assoc]

theorem matching_construction (k r a : ℕ) (hk : 2≤k) (hr : 0<r) (ha : 1≤a)
    (hprev : balancedTop (k+r) r (a-1)<k-1)
    (hq : requestCount (k+r) k < Fintype.card F) :
    ∃ C : (Input k r → F) →ₗ[F] (Block k r → F),
      LocalityTwo C ∧ MDS C ∧ GapAt C (a+1) := by
  classical
  let g := groupOf k r
  have hcard : Fintype.card (Input k r) = k := card_input k r hr
  have hgq : requestCount (Fintype.card (Groups r)+Fintype.card (Input k r))
      (Fintype.card (Input k r)) < Fintype.card F := by
    simpa [hcard,Nat.add_comm] using hq
  obtain ⟨x,hfull,hsmall⟩ := anchors_for_all_sets (F:=F) g (by omega) hgq
  let C := encodeLinear g x
  have hm : MDS C := by
    intro T hT i
    obtain ⟨U,hUT,hU⟩ := Finset.exists_subset_card_eq hT
    apply determines_mono C hUT
    change Determines (encode g x) U i
    rw [decode_span,hfull U hU]
    exact Submodule.mem_top
  refine ⟨C,?_,hm,?_⟩
  · intro i
    let T : Finset (Block k r) := {Sum.inl i.1,Sum.inr i}
    refine ⟨T,by simp [T,Finset.card_pair],?_⟩
    change Determines (encode g x) T i
    rw [decode_span]
    apply difference_le_survival g x T
    rw [basis_mem_differences_iff]
    simp [T,g,groupOf]
  · intro S hS
    have hlt : S.card<Fintype.card (Input k r) := by
      by_contra! h
      have he : determined C S = Finset.univ := by
        ext i
        simp only [mem_determined,Finset.mem_univ,iff_true]
        exact hm S h i
      simp [he] at hS
    obtain ⟨T,hST,_,hT⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ S) (show S.card≤k-1 by omega)
      (show k-1≤(Finset.univ : Finset (Block k r)).card by simp [card_output k r hr]; omega)
    have hp : determined C T = paired k r T := by
      ext i
      rw [mem_determined]
      change Determines (encode g x) T i ↔ _
      rw [decode_span, hsmall T (by omega) i, basis_mem_differences_iff]
      simp [paired,g,groupOf]
    have hsub : determined C S ⊆ determined C T := by
      intro i hi
      exact (mem_determined C T i).mpr (determines_mono C hST i ((mem_determined C S i).mp hi))
    have hu := Finset.card_le_card hsub
    rw [hp] at hu
    have hb := paired_bound k r a hr ha hprev T hT
    omega

theorem exact_tradeoff (k r a : ℕ) (hk : 2≤k) (hr : 0<r) (ha : 1≤a) (har : a≤r)
    (hall : k-1≤balancedTop (k+r) r a)
    (hprev : balancedTop (k+r) r (a-1)<k-1)
    (hq : requestCount (k+r) k < Fintype.card F) :
    ∃ C : (Input k r → F) →ₗ[F] (Block k r → F),
      LocalityTwo C ∧ MDS C ∧ (∀ s, GapAt C s ↔ s≤a+1) := by
  classical
  obtain ⟨C,hl,hm,hg⟩ := matching_construction (F:=F) k r a hk hr ha hprev hq
  refine ⟨C,hl,hm,?_⟩
  intro s
  constructor
  · intro hs
    have hA : 1<Fintype.card F := Fintype.one_lt_card
    apply locality_two_converse C hA (by rw [card_input k r hr]; omega) hl hs a ha
    · rw [card_input k r hr,card_output k r hr]; omega
    · rw [card_input k r hr,card_output k r hr,show k+r-k=r by omega]
      exact hall
  · intro hs S hS
    exact hs.trans (hg S hS)

#print axioms matching_construction
#print axioms exact_tradeoff
end Unshardable
