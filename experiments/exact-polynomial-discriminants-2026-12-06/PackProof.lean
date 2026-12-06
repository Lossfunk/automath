import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs

/-- Deleting one leading coefficient factor per last row/column changes
    the determinant's product by the square, whether the corner is chosen
    or the two factors are in separate entries. -/
theorem two_det_cases {R : Type*} [CommRing R] (a x y w : R) :
    (a*x)*(a*y)*w = a^2*(x*y*w) ∧
    (a*a*x)*w = a^2*(x*w) := by
  constructor <;> ring

/-- Move a negative balanced digit into the usual nonnegative range.
    Both encodings give exactly the same integer. -/
theorem negative_digit (base digit tail : Int) :
    digit + base*tail = (digit+base) + base*(tail-1) := by ring

/-- The low digit of a packed integer is unique once restricted to a
    half-open interval of width one base. -/
theorem unique_digit (base a b q : Int)
    (hp : 0 < base) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a < base) (hb' : b < base) (h : a = b + base*q) : a = b := by
  have hc := congrArg (fun x : Int => x % base) h
  simpa [Int.add_emod, Int.mul_emod, Int.emod_eq_of_lt ha ha',
    Int.emod_eq_of_lt hb hb'] using hc

/-- Exact mixed-radix exponent assignment has no collision in its first axis. -/
theorem no_lane_alias (a b c d stride : Int) (h : 0 < stride)
    (a0 : 0 ≤ a) (c0 : 0 ≤ c) (a1 : a < stride) (c1 : c < stride)
    (eq : a + stride*b = c + stride*d) : a = c := by
  apply unique_digit stride a c (d-b) h a0 c0 a1 c1
  calc
    a = (a + stride*b) - stride*b := by ring
    _ = (c + stride*d) - stride*b := by rw [eq]
    _ = c + stride*(d-b) := by ring

#print axioms two_det_cases
#print axioms negative_digit
#print axioms unique_digit
#print axioms no_lane_alias

def boundedNorm (xs : List Int) := (xs.map abs).sum

theorem sum_norm (xs : List Int) : |xs.sum| ≤ boundedNorm xs := by
  induction xs with
  | nil => simp [boundedNorm]
  | cons a xs ih =>
    simp only [List.sum_cons, boundedNorm, List.map_cons] at *
    exact le_trans (abs_add_le a xs.sum) (add_le_add_left ih _)

/-- Every coefficient contribution from a product is bounded by the
    product of the original contribution bounds. -/
theorem coeff_prod (a b A B : Int) (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a*b| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) (le_trans (abs_nonneg _) ha)

/-- If the digit bound stays strictly below a half-base, translating the
    signed range to start at zero gives a unique representative. -/
theorem signed_digit_unique (B M c d q : Int) (hm : 2*M < B)
    (cl : -M ≤ c) (ch : c ≤ M) (dl : -M ≤ d) (dh : d ≤ M)
    (h : c = d+B*q) : c=d := by
  have h' := unique_digit B (c+M) (d+M) q (by omega) (by omega) (by omega)
    (by omega) (by omega) (by rw [h]; ring)
  omega

#print axioms sum_norm
#print axioms coeff_prod
#print axioms signed_digit_unique
