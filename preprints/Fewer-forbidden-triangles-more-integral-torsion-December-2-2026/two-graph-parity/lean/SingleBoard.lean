import SingleOrientation
import Mathlib.Tactic.IntervalCases
import KernelAgrees
set_option maxRecDepth 45000
set_option maxHeartbeats 0
namespace ExactFull.Single
open SingleOrientation TriangleLocal
abbrev Idx := Fin 35

def labels : List (List ℕ) := [[0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 2, 3], [0, 2, 4], [0, 2, 5], [0, 2, 6], [0, 3, 4], [0, 3, 5], [0, 3, 6], [0, 4, 5], [0, 4, 6], [0, 5, 6], [1, 2, 3], [1, 2, 4], [1, 2, 5], [1, 2, 6], [1, 3, 4], [1, 3, 5], [1, 3, 6], [1, 4, 5], [1, 4, 6], [1, 5, 6], [2, 3, 4], [2, 3, 5], [2, 3, 6], [2, 4, 5], [2, 4, 6], [2, 5, 6], [3, 4, 5], [3, 4, 6], [3, 5, 6], [4, 5, 6]]
def co (a : Idx) := (List.range 7).filter fun i => !(labels[a.val]!.contains i)
def neigh (a : Idx) (i : Fin 4) : Idx := ⟨min 34 (labels.idxOf ((co a).filter (· != (co a)[i.val]!))),by omega⟩
def g (a : Idx) : Bool := (labels[a.val]!.sum % 2 == 0)
def revslot (a : Idx) (i : Fin 4) : Fin 4 := ⟨min 3 ((List.range 4).findIdx fun j => neigh (neigh a i) ⟨j%4,by omega⟩ == a),by omega⟩
def boardCheck (a : ℕ) : Bool :=
  (List.range 4).all fun j => let i : Fin 4 := ⟨j%4,by omega⟩
    let A : Idx := ⟨a%35,by omega⟩
    (neigh (neigh A i) (revslot A i) == A) &&
    ((pos i == pos (revslot A i)) == (g A != g (neigh A i)))
theorem checkedBoard : ∀ a ∈ List.range 35, boardCheck a=true := all_check (by decide +kernel)
def signed : SignedBoard Idx where
  neighbour := neigh
  gauge := g
  reverseSlot := revslot
  reverse a i := by
    have h := List.all_eq_true.mp (checkedBoard a.val (List.mem_range.mpr a.isLt)) i.val
      (List.mem_range.mpr i.isLt)
    simp only [Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt i.isLt,Bool.and_eq_true] at h
    exact beq_iff_eq.mp h.1
  sign a i := by
    have h := List.all_eq_true.mp (checkedBoard a.val (List.mem_range.mpr a.isLt)) i.val
      (List.mem_range.mpr i.isLt)
    simp only [Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt i.isLt,Bool.and_eq_true] at h
    have he := h.2
    have hp : (pos i == pos (revslot a i)) = (g a != g (neigh a i)) := beq_iff_eq.mp he
    constructor
    · intro h
      have eq := (beq_iff_eq.mpr h)
      rw [eq] at hp
      exact fun hc => by simp [hc] at hp
    · intro h
      have hb : (g a != g (neigh a i)) = true := by
        cases ha : g a <;> cases hn : g (neigh a i) <;> simp_all
      exact beq_iff_eq.mp (hp.trans hb)
theorem evenConnected (a : Idx) : EvenReach (Adjacency signed) 0 a := by
  have h0 : EvenReach (Adjacency signed) 0 0 := .start

  have h4 : EvenReach (Adjacency signed) 0 4 :=
    .step (b := 31) h0 ⟨3,by decide +kernel⟩ ⟨2,by decide +kernel⟩
  have h8 : EvenReach (Adjacency signed) 0 8 :=
    .step (b := 31) h0 ⟨3,by decide +kernel⟩ ⟨1,by decide +kernel⟩
  have h18 : EvenReach (Adjacency signed) 0 18 :=
    .step (b := 31) h0 ⟨3,by decide +kernel⟩ ⟨0,by decide +kernel⟩
  have h3 : EvenReach (Adjacency signed) 0 3 :=
    .step (b := 32) h0 ⟨2,by decide +kernel⟩ ⟨2,by decide +kernel⟩
  have h7 : EvenReach (Adjacency signed) 0 7 :=
    .step (b := 32) h0 ⟨2,by decide +kernel⟩ ⟨1,by decide +kernel⟩
  have h17 : EvenReach (Adjacency signed) 0 17 :=
    .step (b := 32) h0 ⟨2,by decide +kernel⟩ ⟨0,by decide +kernel⟩
  have h2 : EvenReach (Adjacency signed) 0 2 :=
    .step (b := 33) h0 ⟨1,by decide +kernel⟩ ⟨2,by decide +kernel⟩
  have h6 : EvenReach (Adjacency signed) 0 6 :=
    .step (b := 33) h0 ⟨1,by decide +kernel⟩ ⟨1,by decide +kernel⟩
  have h16 : EvenReach (Adjacency signed) 0 16 :=
    .step (b := 33) h0 ⟨1,by decide +kernel⟩ ⟨0,by decide +kernel⟩
  have h1 : EvenReach (Adjacency signed) 0 1 :=
    .step (b := 34) h0 ⟨0,by decide +kernel⟩ ⟨2,by decide +kernel⟩
  have h5 : EvenReach (Adjacency signed) 0 5 :=
    .step (b := 34) h0 ⟨0,by decide +kernel⟩ ⟨1,by decide +kernel⟩
  have h15 : EvenReach (Adjacency signed) 0 15 :=
    .step (b := 34) h0 ⟨0,by decide +kernel⟩ ⟨0,by decide +kernel⟩
  have h11 : EvenReach (Adjacency signed) 0 11 :=
    .step (b := 28) h1 ⟨3,by decide +kernel⟩ ⟨1,by decide +kernel⟩
  have h21 : EvenReach (Adjacency signed) 0 21 :=
    .step (b := 28) h1 ⟨3,by decide +kernel⟩ ⟨0,by decide +kernel⟩
  have h10 : EvenReach (Adjacency signed) 0 10 :=
    .step (b := 29) h1 ⟨2,by decide +kernel⟩ ⟨1,by decide +kernel⟩
  have h20 : EvenReach (Adjacency signed) 0 20 :=
    .step (b := 29) h1 ⟨2,by decide +kernel⟩ ⟨0,by decide +kernel⟩
  have h9 : EvenReach (Adjacency signed) 0 9 :=
    .step (b := 30) h1 ⟨1,by decide +kernel⟩ ⟨1,by decide +kernel⟩
  have h19 : EvenReach (Adjacency signed) 0 19 :=
    .step (b := 30) h1 ⟨1,by decide +kernel⟩ ⟨0,by decide +kernel⟩
  have h13 : EvenReach (Adjacency signed) 0 13 :=
    .step (b := 26) h2 ⟨3,by decide +kernel⟩ ⟨1,by decide +kernel⟩
  have h23 : EvenReach (Adjacency signed) 0 23 :=
    .step (b := 26) h2 ⟨3,by decide +kernel⟩ ⟨0,by decide +kernel⟩
  have h12 : EvenReach (Adjacency signed) 0 12 :=
    .step (b := 27) h2 ⟨2,by decide +kernel⟩ ⟨1,by decide +kernel⟩
  have h22 : EvenReach (Adjacency signed) 0 22 :=
    .step (b := 27) h2 ⟨2,by decide +kernel⟩ ⟨0,by decide +kernel⟩
  have h14 : EvenReach (Adjacency signed) 0 14 :=
    .step (b := 25) h3 ⟨3,by decide +kernel⟩ ⟨1,by decide +kernel⟩
  have h24 : EvenReach (Adjacency signed) 0 24 :=
    .step (b := 25) h3 ⟨3,by decide +kernel⟩ ⟨0,by decide +kernel⟩
  have h27 : EvenReach (Adjacency signed) 0 27 :=
    .step (b := 22) h5 ⟨3,by decide +kernel⟩ ⟨0,by decide +kernel⟩
  have h26 : EvenReach (Adjacency signed) 0 26 :=
    .step (b := 23) h5 ⟨2,by decide +kernel⟩ ⟨0,by decide +kernel⟩
  have h25 : EvenReach (Adjacency signed) 0 25 :=
    .step (b := 24) h5 ⟨1,by decide +kernel⟩ ⟨0,by decide +kernel⟩
  have h29 : EvenReach (Adjacency signed) 0 29 :=
    .step (b := 20) h6 ⟨3,by decide +kernel⟩ ⟨0,by decide +kernel⟩
  have h28 : EvenReach (Adjacency signed) 0 28 :=
    .step (b := 21) h6 ⟨2,by decide +kernel⟩ ⟨0,by decide +kernel⟩
  have h30 : EvenReach (Adjacency signed) 0 30 :=
    .step (b := 19) h7 ⟨3,by decide +kernel⟩ ⟨0,by decide +kernel⟩
  have h32 : EvenReach (Adjacency signed) 0 32 :=
    .step (b := 17) h9 ⟨3,by decide +kernel⟩ ⟨0,by decide +kernel⟩
  have h31 : EvenReach (Adjacency signed) 0 31 :=
    .step (b := 18) h9 ⟨2,by decide +kernel⟩ ⟨0,by decide +kernel⟩
  have h33 : EvenReach (Adjacency signed) 0 33 :=
    .step (b := 16) h10 ⟨3,by decide +kernel⟩ ⟨0,by decide +kernel⟩
  have h34 : EvenReach (Adjacency signed) 0 34 :=
    .step (b := 15) h12 ⟨3,by decide +kernel⟩ ⟨0,by decide +kernel⟩
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · exact h26
  · exact h27
  · exact h28
  · exact h29
  · exact h30
  · exact h31
  · exact h32
  · exact h33
  · exact h34
end ExactFull.Single
#print axioms ExactFull.Single.evenConnected
