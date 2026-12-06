import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Spacing

def pairCost (p q a b : ℚ) : ℚ :=
  (p*q)/(p+q)*(b-a)^2

theorem two_point_cost (p q a b : ℚ) (h : p+q≠0) :
    let m := (p*a+q*b)/(p+q)
    p*(a-m)^2 + q*(b-m)^2 = pairCost p q a b := by
  dsimp [pairCost]
  field_simp
  ring

theorem affine_cost (p q a b c d : ℚ) :
    pairCost p q (c*a+d) (c*b+d) = c^2 * pairCost p q a b := by
  unfold pairCost; ring

/-- Four positive occupied levels partitioned into three nonempty ordered
    groups must have exactly one adjacent doubleton. -/
theorem four_into_three (a b c : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h : a+b+c = 4) :
    (a=2 ∧ b=1 ∧ c=1) ∨ (a=1 ∧ b=2 ∧ c=1) ∨ (a=1 ∧ b=1 ∧ c=2) := by
  omega

theorem physical_fixture :
    pairCost 1 1 0 100 = 5000 ∧
    pairCost 1 4 100 200 = 8000 ∧
    pairCost 4 1 200 201 = 4/5 ∧
    pairCost 4 1 200 201 < pairCost 1 1 0 100 ∧
    pairCost 4 1 200 201 < pairCost 1 4 100 200 := by norm_num [pairCost]

theorem index_fixture :
    pairCost 1 1 0 1 = 1/2 ∧
    pairCost 1 4 1 2 = 4/5 ∧
    pairCost 4 1 2 3 = 4/5 ∧
    pairCost 1 1 0 1 < pairCost 1 4 1 2 ∧
    pairCost 1 1 0 1 < pairCost 4 1 2 3 := by norm_num [pairCost]

#print axioms two_point_cost
#print axioms affine_cost
#print axioms four_into_three
#print axioms physical_fixture
#print axioms index_fixture

def leftClosedLabel (t u a : ℤ) : ℕ := (if t ≤ a then 1 else 0) + (if u ≤ a then 1 else 0)
def rightClosedLabel (t u a : ℤ) : ℕ := (if t < a then 1 else 0) + (if u < a then 1 else 0)

theorem cut_equality_fixture :
    ([0,1,2] : List ℤ).map (leftClosedLabel 0 1) = [1,2,2] ∧
    ([0,1,2] : List ℤ).map (rightClosedLabel 0 1) = [0,1,2] := by decide

#print axioms cut_equality_fixture
end Spacing
