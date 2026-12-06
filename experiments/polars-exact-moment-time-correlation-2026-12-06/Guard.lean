import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-- A square or cross product of guarded values fits the per-term budget. -/
theorem product_guard (x y : Int)
    (hx : -1000000 ≤ x ∧ x ≤ 1000000) (hy : -1000000 ≤ y ∧ y ≤ 1000000) :
    -1000000000000 ≤ x * y ∧ x * y ≤ 1000000000000 := by
  obtain ⟨hx1,hx2⟩ := hx
  obtain ⟨hy1,hy2⟩ := hy
  constructor
  · by_cases h : 0 ≤ x
    · nlinarith [mul_nonneg h (show 0 ≤ y + 1000000 by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ 1000000 - y by omega)]
  · by_cases h : 0 ≤ x
    · nlinarith [mul_nonneg h (show 0 ≤ 1000000 - y by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ 1000000 + y by omega)]

theorem sum_guard (xs : List Int) (h : ∀ x ∈ xs, -1000000000000 ≤ x ∧ x ≤ 1000000000000) :
    -(1000000000000 * (xs.length : Int)) ≤ xs.sum ∧
     xs.sum ≤ 1000000000000 * (xs.length : Int) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have hb := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.sum_cons, mul_add, mul_one]
    omega

theorem machine_sum (xs : List Int) (hn : xs.length ≤ 4000000)
    (h : ∀ x ∈ xs, -1000000000000 ≤ x ∧ x ≤ 1000000000000) :
    -(2^63 : Int) < xs.sum ∧ xs.sum < (2^63 : Int) := by
  have h' := sum_guard xs h
  omega

theorem machine_determinant (k sxx sx sy : Int) (hk : 0 ≤ k ∧ k ≤ 4000000)
    (ha : -4000000000000000000 ≤ sxx ∧ sxx ≤ 4000000000000000000)
    (hb : -4000000000000000000 ≤ sx ∧ sx ≤ 4000000000000000000)
    (hc : -4000000000000000000 ≤ sy ∧ sy ≤ 4000000000000000000) :
    -(2^127 : Int) < k*sxx-sx*sy ∧ k*sxx-sx*sy < (2^127 : Int) := by
  obtain ⟨hk1,hk2⟩ := hk; obtain ⟨ha1,ha2⟩ := ha; obtain ⟨hb1,hb2⟩ := hb; obtain ⟨hc1,hc2⟩ := hc
  have h1 := mul_nonneg hk1 (show 0 ≤ sxx + 4000000000000000000 by omega)
  have h2 := mul_nonneg hk1 (show 0 ≤ 4000000000000000000 - sxx by omega)
  have h3 := mul_nonneg (show 0 ≤ sx + 4000000000000000000 by omega) (show 0 ≤ sy + 4000000000000000000 by omega)
  have h4 := mul_nonneg (show 0 ≤ sx + 4000000000000000000 by omega) (show 0 ≤ 4000000000000000000 - sy by omega)
  constructor <;> norm_num <;> nlinarith

#print axioms product_guard
#print axioms sum_guard
#print axioms machine_sum
#print axioms machine_determinant
