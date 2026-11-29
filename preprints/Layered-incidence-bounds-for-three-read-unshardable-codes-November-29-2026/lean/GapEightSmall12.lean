import GapEightFour
import Mathlib.Data.List.FinRange

open Finset
namespace Unshardable.GapEightFour

def listCheck {n k : ℕ} (I : Fin n → List (Fin k)) (lim a b : ℕ) : Bool :=
  (List.range (lim+1)).all fun t =>
    ((List.finRange n).sublistsLen t).all fun P =>
      decide (a * t ≤ b * (P.flatMap I).dedup.length)

theorem listCheck_sound {n k : ℕ} (I : Fin n → List (Fin k)) (lim a b : ℕ)
    (h : listCheck I lim a b = true)
    (E : Finset (Fin n)) (hE : E.card ≤ lim) :
    a * E.card ≤ b * (E.biUnion (fun x => (I x).toFinset)).card := by
  let P := E.sort (· ≤ ·)
  have hP : P.toFinset = E := Finset.sort_toFinset _ _
  have hlen : P.length = E.card := Finset.length_sort _
  have hsort : P.Sorted (· ≤ ·) := by
    exact E.sort_sorted _
  have hn : P.Nodup := E.sort_nodup _
  have hperm : List.Subperm P (List.finRange n) := List.subperm_of_subset hn (fun i _ => List.mem_finRange i)
  have hs := List.sublist_of_subperm_of_sorted hperm hsort (List.pairwise_le_finRange n)
  have ht := List.all_eq_true.mp h E.card (List.mem_range.mpr (by omega))
  have hC := of_decide_eq_true
    (List.all_eq_true.mp ht P (List.mem_sublistsLen.mpr ⟨hs,hlen⟩))
  have hB : (P.flatMap I).dedup.toFinset = E.biUnion (fun x => (I x).toFinset) := by
    ext x
    simp only [List.mem_toFinset,List.mem_dedup,List.mem_flatMap,Finset.mem_biUnion, ← hP]
  rw [← hB,List.toFinset_card_of_nodup (List.nodup_dedup _)]
  exact hC

namespace Small12

def supportList (i : Fin 11) : List (Fin 12) :=
  ![[1,4,5],[2,7,8],[0,9,11],[3,4,8],[4,9,10],[2,5,6],[3,6,10],
    [0,2,10],[0,1,8],[3,7,11],[1,6,11]] i

def support (i : Fin 11) : Finset (Fin 12) := (supportList i).toFinset

def inc (i : Fin 12) : List (Fin 11) :=
  ![[2,7,8],[0,8,10],[1,5,7],[3,6,9],[0,3,4],[0,5],
    [5,6,10],[1,9],[1,3,8],[2,4],[4,6,7],[2,9,10]] i

def pivot (i : Fin 11) : Fin 12 := ![4,7,9,8,10,2,3,0,1,11,6] i

lemma inc_eq (v : Fin 12) : (inc v).toFinset = incidence support v := by
  fin_cases v <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma finite_check : listCheck inc 5 3 2 = true := by decide +kernel

def layout : Layout (Fin 11) (Fin 12) where
  support := support
  support_size := by decide
  pivot := pivot
  pivot_mem := by decide
  pivot_inj := by
    change ∀ a b : Fin 11, pivot a = pivot b → a = b
    decide
  cover := by
    intro E hE
    have h := listCheck_sound inc 5 3 2 finite_check E hE
    have he : (fun x => (inc x).toFinset) = incidence support := funext inc_eq
    simpa only [affected,he] using h

def four : SizedLayout 44 48 :=
  ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,by simp,by simp,
    append (append layout layout) (append layout layout)⟩

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem exact_44_at_48 :
    let K := GaloisField 2 21
    letI : Fintype K := Fintype.ofFinite _
    letI := four.finM
    letI := four.finV
    letI := four.decM
    letI := four.decV
    ∃ C : (four.M→K) →ₗ[K] (four.V→K), Locality C 3 ∧ MDS C ∧ GapAt C 8 := by
  exact realize_sized four (a := 7) (by decide) (by decide) (by decide)

#print axioms exact_44_at_48
end Small12
end Unshardable.GapEightFour
