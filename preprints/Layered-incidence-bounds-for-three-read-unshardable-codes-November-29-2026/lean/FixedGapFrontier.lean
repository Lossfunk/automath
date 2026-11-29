import FixedGap93

namespace Unshardable
variable {A M V : Type*} [Fintype A] [Fintype M] [Fintype V] [DecidableEq M] [DecidableEq V]

/-- A gap-eight code using three fixed reads needs at least three extra symbols
and cannot use exactly three unless the message has at least ninety symbols. -/
theorem fixed_gap_eight_redundancy_lower
    (C : (M → A) → V → A)
    (hA : 1 < Fintype.card A) (hk : 0 < Fintype.card M)
    (hLocal : Locality C 3) (hGap : GapAt C 8) :
    Fintype.card M + 3 ≤ Fintype.card V ∧
      (Fintype.card V = Fintype.card M + 3 → 90 ≤ Fintype.card M) := by
  have hv := locality_implies_length_at_least_dimension C 3 hA hLocal
  let r := Fintype.card V - Fintype.card M
  have hn : Fintype.card V = Fintype.card M + r := by dsimp [r]; omega
  have hr : 3 ≤ r := by
    by_cases hz : r = 0
    · have H := square_code_gap_le_locality C 3 8 hA hk (by omega) hLocal hGap
      omega
    by_contra! hr
    have H := near_full_gap C 3 r 8 hk hLocal hn (by decide) (by omega) hA hGap
    have hh := (le_min_iff.mp H).2
    omega
  refine ⟨by omega, fun he => ?_⟩
  have h := optimal_gap_three_reads_requires_length C 3 (by decide) hA hLocal he hk
    (by simpa using hGap)
  omega

#print axioms fixed_gap_eight_redundancy_lower
end Unshardable
