import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Each bit is one of the six directed strict comparisons among three null models.
   A bit remains set in the intersection exactly when its direction is unanimous. -/
def rowMask (r : Nat × Nat × Nat) : Nat :=
  let (a,b,c) := r
  (if a < b then 1 else 2) + (if a < c then 4 else 8) + (if b < c then 16 else 32)

def rankings : List (Nat × Nat × Nat) :=
  [(2,3,4),(2,4,3),(3,2,4),(3,4,2),(4,2,3),(4,3,2)]

def rejected (n mask : Nat) : Nat :=
  if mask == 0 then 0 else
  match n with
  | 0 => 1
  | k+1 => ((rankings.map rowMask).map (fun m => rejected k (mask &&& m))).sum

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem exact_count : rejected 6 63 = 3990 := by decide

theorem above_nominal : (3990 : ℚ) / 46656 > 1 / 20 := by norm_num

/- Minimum and next attainable one-sided exact p-values for signed ranks 1..6. -/
theorem fixed_cutoff : (1 : ℚ) / 64 < (1/20) / 3 ∧
    (1/20) / 3 < (2 : ℚ) / 64 := by norm_num

theorem holm_stops : (1 : ℚ) / 64 > (1/20) / 6 := by norm_num

/- Friedman Q = (36+a²+b²+c²)/10 - 90, where a+b+c=54.
   The rational lower bound does not certify a chi-square computation. -/
theorem gate_lower_bound (a b c : ℚ) (h : a+b+c=54) :
    (36+a^2+b^2+c^2)/10 - 90 ≥ 54/5 := by
  nlinarith [sq_nonneg (a-18),sq_nonneg (b-18),sq_nonneg (c-18)]

#print axioms exact_count
#print axioms above_nominal
#print axioms fixed_cutoff
#print axioms holm_stops
#print axioms gate_lower_bound
