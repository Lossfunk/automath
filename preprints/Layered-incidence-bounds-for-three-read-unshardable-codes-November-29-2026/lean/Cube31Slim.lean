import CubeBasics
open Finset
namespace Unshardable.Cube31

def incList : Nat → List (Fin 30)
  | 0 => [8, 9]
  | 1 => [18, 19]
  | 2 => [28, 29]
  | 3 => [0, 1, 8]
  | 4 => [2, 3, 8]
  | 5 => [4, 5, 9]
  | 6 => [6, 7, 9]
  | 7 => [10, 11, 18]
  | 8 => [12, 13, 18]
  | 9 => [14, 15, 19]
  | 10 => [16, 17, 19]
  | 11 => [20, 21, 28]
  | 12 => [22, 23, 28]
  | 13 => [24, 25, 29]
  | 14 => [26, 27, 29]
  | 15 => [0, 10, 20]
  | 16 => [0, 12, 22]
  | 17 => [2, 10, 24]
  | 18 => [2, 12, 26]
  | 19 => [4, 14, 20]
  | 20 => [4, 16, 22]
  | 21 => [6, 14, 24]
  | 22 => [6, 16, 26]
  | 23 => [1, 11, 21]
  | 24 => [1, 13, 23]
  | 25 => [3, 11, 25]
  | 26 => [3, 13, 27]
  | 27 => [5, 15, 21]
  | 28 => [5, 17, 23]
  | 29 => [7, 15, 25]
  | 30 => [7, 17, 27]
  | _ => []

theorem incList_eq (v : Fin 31) : (incList v.val).toFinset = inc v := by
  fin_cases v <;> decide

def later (a : Nat) := List.range' (a+1) (30-a)

theorem mem_later (a b : Fin 31) (hab : a < b) : b.val ∈ later a.val := by
  rw [later, List.mem_range'_1]
  change a.val < b.val at hab
  have hb := b.isLt
  omega

def checkSmall (a b c : Nat) : List (Fin 30) :=
  incList a ++ incList b ++ incList c

def check4 (a : Nat) : Bool :=
  (later a).all fun b => (later b).all fun c =>
    decide (8 ≤ (checkSmall a b c).dedup.length) ||
      (later c).all fun d => decide (8 ≤ ((checkSmall a b c) ++ incList d).dedup.length)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem check4_all (a : Fin 31) : check4 a.val = true := by
  fin_cases a <;> decide +kernel

theorem set_card (l : List (Fin 30)) : l.toFinset.card = l.dedup.length := by
  have h1 : l.dedup.toFinset = l.toFinset := by ext i; simp
  rw [← h1, List.toFinset_card_of_nodup (List.nodup_dedup _)]

theorem four (a : Fin 31) :
    ∀ b c d : Fin 31, a < b → b < c → c < d →
      8 ≤ (inc a ∪ inc b ∪ inc c ∪ inc d).card := by
  intro b c d hab hbc hcd
  have ha := check4_all a
  unfold check4 at ha
  have hb := (List.all_eq_true.mp ha) _ (mem_later a b hab)
  have hc := (List.all_eq_true.mp hb) _ (mem_later b c hbc)
  rcases Bool.or_eq_true_iff.mp hc with h | h
  · have hh := of_decide_eq_true h
    rw [← set_card] at hh
    have hh2 : 8 ≤ (inc a ∪ inc b ∪ inc c).card := by
      simpa [checkSmall,List.toFinset_append,incList_eq] using hh
    exact hh2.trans (Finset.card_le_card Finset.subset_union_left)
  · have hd := (List.all_eq_true.mp h) _ (mem_later c d hcd)
    have hh := of_decide_eq_true hd
    rw [← set_card] at hh
    simpa [checkSmall,List.toFinset_append,incList_eq] using hh

#print axioms four
end Unshardable.Cube31
