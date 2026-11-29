import CubeProduct

open Finset
namespace Unshardable.GapEight

def balanced_support (i : Fin 13) : Finset (Fin 13) := {i,i-1,i-4}

def balanced_inc (v : Fin 13) : Finset (Fin 13) := {v,v+1,v+4}

theorem balanced_support_size : ∀ i, (balanced_support i).card ≤ 3 := by decide

theorem balanced_pivot_mem : ∀ i, i ∈ balanced_support i := by decide

theorem balanced_inc_eq (v : Fin 13) : incidence balanced_support v = balanced_inc v := by
  fin_cases v <;> decide

theorem balanced_one (a : Fin 13) : 2 ≤ (balanced_inc a).card := by
  fin_cases a <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem balanced_two (a : Fin 13) :
    ∀ b : Fin 13, a < b → 4 ≤ (balanced_inc a ∪ balanced_inc b).card := by
  fin_cases a <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem balanced_three (a : Fin 13) :
    ∀ b c : Fin 13, a < b → b < c → 6 ≤ (balanced_inc a ∪ balanced_inc b ∪ balanced_inc c).card := by
  fin_cases a <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem balanced_four (a : Fin 13) :
    ∀ b c d : Fin 13, a < b → b < c → c < d →
      8 ≤ (balanced_inc a ∪ balanced_inc b ∪ balanced_inc c ∪ balanced_inc d).card := by
  fin_cases a <;> decide +kernel

theorem balanced_cover (E : Finset (Fin 13)) (hE : E.card ≤ 4) :
    2 * E.card ≤ (affected balanced_support E).card := by
  have he := E.sort_toFinset (· ≤ ·)
  have hs := E.sort_sorted_lt
  have hn : (E.sort (· ≤ ·)).length = E.card := Finset.length_sort _
  cases h : E.sort (· ≤ ·) with
  | nil =>
    rw [h] at hn
    simp at hn
    simp [← hn]
  | cons a L =>
    cases L with
    | nil =>
      simp [h] at hn he
      simpa [← hn, ← he, affected, balanced_inc_eq] using balanced_one a
    | cons b L =>
      have hab : a < b := by
        rw [h] at hs
        exact (List.pairwise_cons.mp hs).1 b (by simp)
      cases L with
      | nil =>
        simp [h] at hn he
        have hc : E.card = 2 := hn.symm
        rw [hc]
        simpa [← he, affected, Finset.biUnion_insert, balanced_inc_eq, Finset.union_comm] using balanced_two a b hab
      | cons c L =>
        have hbc : b < c := by
          rw [h] at hs
          exact (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 c (by simp)
        cases L with
        | nil =>
          simp [h] at hn he
          have hc : E.card = 3 := hn.symm
          rw [hc]
          simpa [← he, affected, Finset.biUnion_insert, balanced_inc_eq,
            Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using balanced_three a b c hab hbc
        | cons d L =>
          have hcd : c < d := by
            rw [h] at hs
            exact (List.pairwise_cons.mp (List.pairwise_cons.mp
              (List.pairwise_cons.mp hs).2).2).1 d (by simp)
          cases L with
          | nil =>
            simp [h] at hn he
            have hc : E.card = 4 := hn.symm
            rw [hc]
            simpa [← he, affected, Finset.biUnion_insert, balanced_inc_eq,
              Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using balanced_four a b c d hab hbc hcd
          | cons e L =>
            simp [h] at hn
            omega


#print axioms balanced_cover
end Unshardable.GapEight
