import Lean

-- A length-4q calendar supplies at least q meetings for each free slow edge.
-- It is possible to keep exactly q meetings without increasing either parity load.
theorem trim_meetings (e o q : Nat) (h : q ≤ e + o) :
    ∃ x y : Nat, x ≤ e ∧ y ≤ o ∧ x + y = q := by
  refine ⟨min e q, q - min e q, Nat.min_le_left .., ?_, ?_⟩ <;> omega

-- Residual degree bounds are equivalent to the two parity capacities.
theorem residual_bounds (forcedEven forcedOdd free evenFree : Nat)
    (h : evenFree ≤ free) :
    (forcedEven + evenFree ≤ 2 ∧ forcedOdd + (free - evenFree) ≤ 2) ↔
    (forcedEven ≤ 2 ∧ forcedOdd ≤ 2 ∧
     free + forcedOdd - 2 ≤ evenFree ∧ evenFree ≤ 2 - forcedEven) := by
  omega

-- Every other parity assignment fits at a slow-only vertex of degree at most two.
theorem small_vertex (e o : Nat) (h : e + o ≤ 2) : e ≤ 2 ∧ o ≤ 2 := by
  omega

#print axioms trim_meetings
#print axioms residual_bounds
#print axioms small_vertex
