import Lean.Elab.Tactic.Omega

-- Using one bit for the document cannot reproduce opposite review labels.
theorem noSharedLabel {Paper : Type} (select : Paper → Bool) (p : Paper)
    (e : select p = false) (s : select p = true) : False := by
  rw [e] at s
  contradiction

-- Even an oracle on all surviving records cannot retrieve discarded inclusions.
theorem pruningRecallBound (positive pruned retrieved : Nat)
    (h : retrieved + pruned ≤ positive) :
    retrieved ≤ positive - pruned := by omega

theorem observedLimit (r : Nat) (h : r + 13 ≤ 15) :
    r ≤ 2 := by omega

#print axioms noSharedLabel
#print axioms pruningRecallBound
#print axioms observedLimit
