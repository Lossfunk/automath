import Assemble
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Basic

open Finset
open scoped BigOperators
namespace Unshardable

def balancedTop (n r a : ℕ) : ℕ := a*(n/r)+min a (n%r)

lemma balancedTop_le_mul_succ (n r a : ℕ) :
    balancedTop n r a ≤ a*(n/r+1) := by
  rw [balancedTop,Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add_left (Nat.min_le_left _ _) _

lemma balancedTop_le_remainder (n r a : ℕ) :
    balancedTop n r a ≤ a*(n/r)+n%r := by
  exact Nat.add_le_add_left (Nat.min_le_right _ _) _

lemma exists_large_components {I : Type*} [DecidableEq I] (E : Finset I) (w : I → ℕ)
    (n r a u : ℕ) (hr : E.card=r) (ha : a≤r)
    (he : u+(∑ i∈E,w i)=n) :
    ∃ Q ⊆ E, Q.card=a ∧ balancedTop n r a ≤ u+∑ i∈Q,w i := by
  let high := E.filter (fun i => n/r < w i)
  have hhigh : high ⊆ E := Finset.filter_subset _ _
  by_cases hh : a≤high.card
  · obtain ⟨Q,hQ,hqc⟩ := Finset.exists_subset_card_eq hh
    refine ⟨Q,hQ.trans hhigh,hqc,(balancedTop_le_mul_succ n r a).trans ?_⟩
    calc
      a*(n/r+1) = ∑ i∈Q, (n/r+1) := by simp [hqc]
      _ ≤ ∑ i∈Q,w i := Finset.sum_le_sum (fun i hi => (mem_filter.mp (hQ hi)).2)
      _ ≤ u+∑ i∈Q,w i := Nat.le_add_left _ _
  · obtain ⟨Q,hq1,hq2,hqc⟩ := Finset.exists_subsuperset_card_eq hhigh (by omega : high.card≤a)
      (show a≤E.card by omega)
    refine ⟨Q,hq2,hqc,(balancedTop_le_remainder n r a).trans ?_⟩
    have hlow : (∑ i∈E\Q,w i) ≤ (r-a)*(n/r) := by
      calc
        _ ≤ ∑ _i ∈ E\Q, n/r := Finset.sum_le_sum (fun i hi => by
          obtain ⟨hie,hiq⟩ := mem_sdiff.mp hi
          by_contra! hn
          exact hiq (hq1 (mem_filter.mpr ⟨hie,hn⟩)))
        _ = _ := by simp [Finset.card_sdiff hq2,hr,hqc]
    have hdecomp := Finset.sum_sdiff hq2 (f:=w)
    have hdiv := Nat.mod_add_div n r
    have hmul : (r-a)*(n/r)+a*(n/r)=r*(n/r) := by
      rw [← Nat.add_mul,Nat.sub_add_cancel ha]
    omega

#print axioms exists_large_components
end Unshardable
