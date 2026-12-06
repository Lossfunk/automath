import Lean.Elab.Tactic.Omega

/-- Certificate supplies at least k values at or above the lower bound.
Strictly above it, the rank counts are unchanged by keeping only the strict
survivors and including k copies of the bound. At the bound itself, the
synthetic copies ensure the weak rank count is still at least k. -/
theorem cutoff_certificate
    (k gtAtBound geAtBound gtZ geZ : Nat)
    (zIsBound : Bool) (witness : k ≤ geAtBound) :
    (if zIsBound then gtAtBound < k ∧ k ≤ geAtBound else gtZ < k ∧ k ≤ geZ) ↔
    (if zIsBound then gtAtBound < k ∧ k ≤ gtAtBound + k else gtZ < k ∧ k ≤ geZ) := by
  cases zIsBound <;> simp_all

/-- A value strictly below a certified lower bound cannot be kth. -/
theorem discard_below_bound (k gtZ geAtBound : Nat)
    (hSubset : geAtBound ≤ gtZ) (certificate : k ≤ geAtBound) :
    ¬ gtZ < k := by omega

/-- Threshold masking includes every tied score, independently of IDs. -/
theorem same_threshold_mask (score z newZ : Int) (h : z = newZ) :
    (score < z) = (score < newZ) := by rw [h]

#print axioms cutoff_certificate
#print axioms discard_below_bound
#print axioms same_threshold_mask

/-- A block can compare with an older cutoff. The old cutoff is no larger
    than the current one, so a discarded value still cannot enter the heap. -/
theorem old_heap_cutoff_safe (value old current : Int)
    (h : value ≤ old) (increase : old ≤ current) : ¬ current < value := by omega

#print axioms old_heap_cutoff_safe

/-- Every score strictly above a higher threshold survives the certified filter. -/
theorem strict_survivor_counts (xs : List Int) (bound z : Int) (h : bound ≤ z) :
    ((xs.filter (fun x => decide (bound < x))).filter (fun x => decide (z < x))).length =
    (xs.filter (fun x => decide (z < x))).length := by
  rw [List.filter_filter]
  congr 1
  apply congrArg (fun f : Int → Bool => xs.filter f)
  funext x
  by_cases hz : z < x
  · have hb : bound < x := by omega
    simp [hb, hz]
  · simp [hz]

#print axioms strict_survivor_counts
