import CodeConverse

open Finset
open scoped BigOperators
namespace Unshardable
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
variable (D : I → Finset V) [Fintype (Component D)]

lemma full_component (hNE : ∀ i, (D i).Nonempty)
    (hCap : ∀ S, (inside D S).card≤S.card) (heq : Fintype.card I = Fintype.card V)
    (c : Component D) : ec D c = vc D c := by
  classical
  have hle (j : Component D) : ec D j≤vc D j := hCap (vtx D j)
  have he : ∑ j, (vc D j-ec D j)=0 := by
    rw [Finset.sum_tsub_distrib Finset.univ (fun j _ => hle j),sum_vc,sum_ec D hNE,heq,Nat.sub_self]
  have hc : vc D c-ec D c≤∑ j, (vc D j-ec D j) :=
    Finset.single_le_sum (f:=fun j => vc D j-ec D j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
  have hh := hle c
  omega

theorem unit_capacity_witness (hD : ∀ i, (D i).card≤2) (hNE : ∀ i, (D i).Nonempty)
    (hCap : ∀ S, (inside D S).card≤S.card) (heq : Fintype.card I = Fintype.card V)
    (t : ℕ) (ht : t≤Fintype.card V) :
    ∃ S : Finset V, S.card=t ∧ t≤(inside D S).card+1 := by
  classical
  obtain ⟨T,_,hT,h⟩ := assemble D hD hNE (fun _ => 0) 1 Finset.univ t
    (by rw [pool_univ,Finset.card_univ]; exact ht)
    (fun c _ => by change vc D c≤ec D c+0; rw [full_component D hNE hCap heq c,add_zero])
    (by simp)
  exact ⟨T,hT,by simpa using h⟩

variable {A M : Type*} [Fintype A] [Fintype M] [DecidableEq M]

theorem unit_survival_converse (C : (M → A) → M → A) (hA : 1<Fintype.card A)
    (hl : LocalityTwo C) (t : ℕ) (ht : t≤Fintype.card M) :
    ∃ S : Finset M, S.card=t ∧ t≤(determined C S).card+1 := by
  classical
  choose D hsize hdet using hl
  have hNE (i : M) : (D i).Nonempty := each_recovery_set_nonempty C hA i _ (hdet i)
  have hSub (S : Finset M) : inside D S ⊆ determined C S := by
    intro i hi
    rw [mem_determined]
    exact determines_mono C ((mem_inside D).mp hi) i (hdet i)
  have hCap (S : Finset M) : (inside D S).card ≤ S.card :=
    (Finset.card_le_card (hSub S)).trans (determined_card_le C S hA)
  letI : Finite (Component D) := Quot.finite _
  letI : Fintype (Component D) := Fintype.ofFinite _
  obtain ⟨S,hs,H⟩ := unit_capacity_witness D hsize hNE hCap rfl t ht
  exact ⟨S,hs,H.trans (Nat.add_le_add_right (Finset.card_le_card (hSub S)) _)⟩

#print axioms unit_survival_converse
end Unshardable
