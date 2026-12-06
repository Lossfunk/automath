set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
/- Preserve the multiplicity of distinct label allocations even for tied ratings. -/
def x : List Nat := [5, 5, 5, 6, 4]
def y : List Nat := [6, 6, 7, 7, 6, 5]
def pool := x ++ y
def midrank2 (a : Nat) : Nat :=
  2 * (pool.filter (· < a)).length + (pool.filter (· == a)).length + 1

def sums : List Nat → Nat → List Nat
  | _, 0 => [0]
  | [], _ + 1 => []
  | a :: t, k + 1 => (sums t k).map (a + ·) ++ sums t (k + 1)

def ranks : List Nat := pool.map midrank2
def allocations := sums ranks x.length

theorem observed_and_center :
    (x.map midrank2).sum = 38 ∧ x.length * (pool.length + 1) = 60 := by decide

theorem exact_counts : allocations.length = 462 ∧
    (allocations.filter (· ≤ 38)).length = 17 ∧
    (allocations.filter (38 ≤ ·)).length = 461 ∧
    (allocations.filter (82 ≤ ·)).length = 4 := by decide

theorem opposite_decisions :
    20 * (17 + 4) ≤ 462 ∧ ¬ (20 * (2 * 17) ≤ 462) := by decide
#print axioms observed_and_center
#print axioms exact_counts
#print axioms opposite_decisions
