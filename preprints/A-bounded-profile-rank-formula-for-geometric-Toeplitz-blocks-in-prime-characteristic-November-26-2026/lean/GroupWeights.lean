import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Data.Fintype.Card

open Finset
open scoped BigOperators
namespace ModularToeplitz
variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]

def classes (f : I → K) : Finset K := Finset.univ.image f

lemma classes_card (f : I → K) : (classes f).card ≤ Fintype.card K := by
  simpa using Finset.card_le_card (Finset.subset_univ (classes f))

noncomputable def repr (f : I → K) (k : classes f) : I :=
  Classical.choose (Finset.mem_image.mp k.property)

lemma repr_key (f : I → K) (k : classes f) : f (repr f k) = k.val :=
  (Classical.choose_spec (Finset.mem_image.mp k.property)).2

def weight (f : I → K) (k : K) : ℕ := (Finset.univ.filter (fun i => f i=k)).card

lemma weighted_sum (f : I → K) (h : I → ℕ) (H : ∀ i j, f i=f j → h i=h j) :
    (∑ i, h i) = ∑ k : classes f, weight f k.val * h (repr f k) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g:=f) (s:=Finset.univ)
    (t:=classes f) (fun x _ => Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩) h]
  rw [← Finset.sum_attach (classes f) (fun k => ∑ i ∈ Finset.univ.filter (fun i => f i=k), h i)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_congr rfl (g:=fun _ => h (repr f k)) (fun i hi =>
    H i (repr f k) ((Finset.mem_filter.mp hi).2.trans (repr_key f k).symm))]
  simp [weight]

lemma compressed_iInf {W : Type*} [CompleteLattice W] (f : I → K) (h : I → W)
    (H : ∀ i j, f i=f j → h i=h j) :
    (⨅ i, h i) = ⨅ k : classes f, h (repr f k) := by
  apply le_antisymm
  · apply le_iInf
    intro k
    exact iInf_le _ _
  · apply le_iInf
    intro i
    let k : classes f := ⟨f i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
    have he := H (repr f k) i (repr_key f k)
    rw [← he]
    exact iInf_le _ k

#print axioms weighted_sum
#print axioms compressed_iInf
end ModularToeplitz
