import Gradient
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
namespace EdgeVariance.Conductance
variable {U W : Type*} [Fintype U] [Fintype W]

def row (C : U → W → ℝ) (x : U) : ℝ := ∑ y, C x y
def col (C : U → W → ℝ) (y : W) : ℝ := ∑ x, C x y
def mass (C : U → W → ℝ) : ℝ := ∑ x, row C x

noncomputable def transition (C : U → W → ℝ) : U ⊕ W → U ⊕ W → ℝ
  | .inl _, .inl _ => 0
  | .inl x, .inr y => C x y / row C x
  | .inr y, .inl x => C x y / col C y
  | .inr _, .inr _ => 0

noncomputable def law (C : U → W → ℝ) : U ⊕ W → ℝ
  | .inl x => row C x / (2*mass C)
  | .inr y => col C y / (2*mass C)

def side : U ⊕ W → Bool
  | .inl _ => false
  | .inr _ => true

noncomputable def potential (C : U → W → ℝ) (f : U → ℝ) : U ⊕ W → ℝ
  | .inl x => f x
  | .inr y => ∑ x, (C x y / col C y)*f x

variable (C : U → W → ℝ) (nonneg : ∀ x y, 0 ≤ C x y)
variable (hrow : ∀ x, 0 < row C x) (hcol : ∀ y, 0 < col C y) (hmass : 0 < mass C)

include nonneg hrow hcol in
theorem kernel : isKernel (transition C) := by
  constructor
  · intro a b
    rcases a with x|y <;> rcases b with u|v <;> simp [transition]
    · exact div_nonneg (nonneg x v) (hrow x).le
    · exact div_nonneg (nonneg u y) (hcol y).le
  · intro a
    rw [Fintype.sum_sum_type]
    rcases a with x|y
    · simp only [transition,Finset.sum_const_zero,zero_add,← Finset.sum_div]
      exact div_self (hrow x).ne'
    · simp only [transition,Finset.sum_const_zero,add_zero,← Finset.sum_div]
      exact div_self (hcol y).ne'

include hrow hcol hmass in
theorem reversible : balance (law C) (transition C) := by
  intro a b
  rcases a with x|y <;> rcases b with u|v <;> simp [law,transition]
  · have hx := (hrow x).ne'
    have hv := (hcol v).ne'
    have hm := hmass.ne'
    field_simp [hx,hv,hm] <;> ring
  · have hu := (hrow u).ne'
    have hy := (hcol y).ne'
    have hm := hmass.ne'
    field_simp [hu,hy,hm] <;> ring

include hrow hcol hmass in
theorem law_nonneg (a : U ⊕ W) : 0 ≤ law C a := by
  rcases a with x|y
  · exact div_nonneg (hrow x).le (by positivity)
  · exact div_nonneg (hcol y).le (by positivity)

include hmass in
theorem law_unital : (∑ a, law C a) = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [law,← Finset.sum_div]
  have he : (∑ y, col C y)=mass C := by
    unfold col mass row
    rw [Finset.sum_comm]
  rw [he]
  change mass C /(2*mass C)+mass C/(2*mass C)=1
  field_simp [hmass.ne'] <;> ring

theorem moves_sides : switches (transition C) side := by
  intro a b h
  rcases a <;> rcases b <;> simp [side] at h <;> rfl

theorem harmonic_midpoints (f : U → ℝ) (a : U ⊕ W) (h : side a=true) :
    act (transition C) (potential C f) a = potential C f a := by
  rcases a with x|y
  · simp [side] at h
  · unfold act
    rw [Fintype.sum_sum_type]
    simp [transition,potential]

include nonneg hrow hcol hmass in
theorem exact_network_variance (f : U → ℝ) (n : ℕ) (w : ℕ → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    actualVariance (law C) (transition C) (gradient (potential C f)) n w ≤
      actualVariance (law C) (transition C) (gradient (potential C f)) n (alternating 1) ∧
    actualVariance (law C) (transition C) (gradient (potential C f)) n (alternating 1) =
      2*(n:ℝ)*oneStepSecond (law C) (transition C) (gradient (potential C f)) -
      ∑ x, law C x * iter (transition C) (fun y => (potential C f y-potential C f x)^2) n x := by
  exact exact_harmonic_gradient _ _ (reversible C hrow hcol hmass)
    (law_nonneg C hrow hcol hmass) (kernel C nonneg hrow hcol)
    _ side (moves_sides C) true (harmonic_midpoints C f) n w hw

end EdgeVariance.Conductance
#print axioms EdgeVariance.Conductance.exact_network_variance
#print axioms EdgeVariance.Conductance.law_unital
