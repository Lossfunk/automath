import GenericCode
import Mathlib.Data.Fintype.BigOperators

open Finset
open scoped BigOperators
namespace Unshardable

def leafCap (k r : ℕ) (j : Fin r) : ℕ := k/r + if j.val<k%r then 1 else 0

abbrev Groups (r : ℕ) := Fin r
abbrev Input (k r : ℕ) := Σ j : Fin r, Fin (leafCap k r j)
abbrev Block (k r : ℕ) := Groups r ⊕ Input k r

def groupOf (k r : ℕ) (i : Input k r) : Fin r := i.1

def slots (k r : ℕ) (Q : Finset (Fin r)) : Finset (Input k r) :=
  Finset.univ.filter (fun i => i.1∈Q)

def initial (k r : ℕ) : Finset (Fin r) :=
  Finset.univ.filter (fun j : Fin r => j.val<k%r)

lemma initial_card (k r : ℕ) (hr : 0<r) : (initial k r).card=k%r := by
  let e : Fin (k%r) ≃ initial k r :=
    { toFun := fun i => ⟨⟨i.val,i.isLt.trans (Nat.mod_lt _ hr)⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩⟩
      invFun := fun j => ⟨j.val.val,(Finset.mem_filter.mp j.property).2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  simpa using (Fintype.card_congr e).symm

lemma slots_card (k r : ℕ) (Q : Finset (Fin r)) :
    (slots k r Q).card = ∑ j∈Q,leafCap k r j := by
  classical
  let e : slots k r Q ≃ (Σ j : Q, Fin (leafCap k r j.val)) :=
    { toFun := fun x => ⟨⟨x.val.1,(Finset.mem_filter.mp x.property).2⟩,x.val.2⟩
      invFun := fun x => ⟨⟨x.1.val,x.2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.1.property⟩⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  rw [← Fintype.card_coe,Fintype.card_congr e,Fintype.card_sigma]
  simp [Finset.sum_attach]

lemma sum_leafCap (k r : ℕ) (Q : Finset (Fin r)) :
    (∑ j∈Q,leafCap k r j) = Q.card*(k/r)+(Q∩initial k r).card := by
  classical
  rw [show (Q ∩ initial k r) = Q.filter (fun j : Fin r => j.val<k%r) by ext x; simp [initial]]
  simp only [leafCap,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul]
  congr 1
  rw [← Finset.sum_filter]
  simp

lemma slots_upper (k r : ℕ) (hr : 0<r) (Q : Finset (Fin r)) :
    (slots k r Q).card ≤ Q.card*(k/r)+min Q.card (k%r) := by
  rw [slots_card,sum_leafCap]
  apply Nat.add_le_add_left
  apply le_min (Finset.card_le_card Finset.inter_subset_left)
  rw [← initial_card k r hr]
  exact Finset.card_le_card Finset.inter_subset_right

lemma card_input (k r : ℕ) (hr : 0<r) : Fintype.card (Input k r)=k := by
  have h := slots_card k r (Finset.univ : Finset (Fin r))
  rw [sum_leafCap,Finset.univ_inter,Finset.card_univ,Fintype.card_fin,initial_card k r hr] at h
  have h' : slots k r (Finset.univ : Finset (Fin r)) = Finset.univ := by simp [slots]
  rw [h',Finset.card_univ] at h
  have hdiv := Nat.mod_add_div k r
  omega

lemma card_output (k r : ℕ) (hr : 0<r) : Fintype.card (Block k r)=k+r := by
  rw [Fintype.card_sum,Fintype.card_fin,card_input k r hr,Nat.add_comm]

lemma balanced_at_rate (k r a : ℕ) (hr : 0<r) :
    balancedTop (k+r) r a = a*(k/r) + min a (k%r) + a := by
  have hd : (k+r)/r=k/r+1 := Nat.add_div_right k hr
  have hm : (k+r)%r=k%r := Nat.add_mod_right k r
  rw [balancedTop,hd,hm,Nat.mul_add,Nat.mul_one]
  omega

#print axioms slots_upper
#print axioms card_input
end Unshardable
