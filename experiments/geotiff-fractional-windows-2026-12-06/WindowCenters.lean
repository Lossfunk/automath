import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-- The error at a sample center is bounded by its two endpoint errors. -/
theorem convex_error_bound (a b t d : ℚ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : -d ≤ a) (ha' : a ≤ d) (hb : -d ≤ b) (hb' : b ≤ d) :
    -d ≤ (1-t)*a + t*b ∧ (1-t)*a + t*b ≤ d := by
  have h : 0 ≤ 1-t := sub_nonneg.mpr ht'
  constructor
  · linarith [mul_le_mul_of_nonneg_left ha h, mul_le_mul_of_nonneg_left hb ht]
  · linarith [mul_le_mul_of_nonneg_left ha' h, mul_le_mul_of_nonneg_left hb' ht]

/-- At 1:1 resolution a center with total error below half a pixel stays in its pixel. -/
theorem centered_sample (i : ℤ) (e : ℚ) (hlo : -(1/2) < e) (hhi : e < 1/2) :
    ⌊(i : ℚ) + 1/2 + e⌋ = i := by
  apply Int.floor_eq_iff.mpr
  constructor <;> linarith

/-- For a one-to-one read, endpoint error below half a pixel is sufficient. -/
theorem nearest_one_to_one (i : ℤ) (a b t d : ℚ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : -d ≤ a) (ha' : a ≤ d) (hb : -d ≤ b) (hb' : b ≤ d) (hd : d < 1/2) :
    ⌊(i : ℚ) + 1/2 + ((1-t)*a + t*b)⌋ = i := by
  obtain ⟨hlo, hhi⟩ := convex_error_bound a b t d ht ht' ha ha' hb hb'
  exact centered_sample i _ (by linarith) (by linarith)

/-- Near-integer snapping is not valid for arbitrary nearest-neighbor decimation.
    This witness includes the generic GDAL path's 10^-10 epsilon. -/
theorem nearest_decimation_changes :
    ⌊(1 : ℚ) - 5/1000000000 + 2/2 + 1/10000000000⌋ = 1 ∧
    ⌊(1 : ℚ) + 2/2 + 1/10000000000⌋ = 2 := by
  constructor <;> apply Int.floor_eq_iff.mpr <;> norm_num

#print axioms convex_error_bound
#print axioms centered_sample
#print axioms nearest_one_to_one
#print axioms nearest_decimation_changes
