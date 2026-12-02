import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HiddenAtom
noncomputable section
set_option linter.unusedSectionVars false
open scoped BigOperators
open Finset
variable {J : Type*} [Fintype J]

def expectation (m f : J→ℝ) := ∑ j : J, m j*f j
def prob (m : J→ℝ) : Prop := (∀ j, 0≤m j) ∧ (∑ j : J, m j)=1

theorem exp_add (m f g : J→ℝ) : expectation m (fun j => f j+g j) =
    expectation m f + expectation m g := by simp [expectation,mul_add,sum_add_distrib]

theorem exp_sub_left (m n f : J→ℝ) : expectation (fun j => m j-n j) f =
    expectation m f-expectation n f := by simp [expectation,sub_mul,sum_sub_distrib]

theorem exp_bound (m f : J→ℝ) {ε : ℝ} (hm : prob m) (hf : ∀ j, |f j|≤ε) :
    |expectation m f|≤ε := by
  have hi := abs_sum_le_sum_abs (fun j => m j*f j) (univ : Finset J)
  refine le_trans hi ?_
  calc
    ∑ j : J, |m j*f j| ≤ ∑ j : J, m j*ε := by
      apply sum_le_sum; intro j _
      rw [abs_mul,abs_of_nonneg (hm.1 j)]
      exact mul_le_mul_of_nonneg_left (hf j) (hm.1 j)
    _ = ε := by rw [← sum_mul,hm.2,one_mul]

/-- Approximate a target by an observable score to bound the diameter of
every observational fiber, regardless of how the score was obtained. -/
theorem upper_width (m n f g : J→ℝ) {ε : ℝ} (hm : prob m) (hn : prob n)
    (hf : ∀ j, |f j-g j|≤ε) (same : expectation m g=expectation n g) :
    |expectation m f-expectation n f|≤2*ε := by
  have h₁ := exp_bound m (fun j => f j-g j) hm hf
  have h₂ := exp_bound n (fun j => f j-g j) hn hf
  rw [show expectation m (fun j => f j-g j)=expectation m f-expectation m g from by
      simp [expectation,mul_sub,sum_sub_distrib]] at h₁
  rw [show expectation n (fun j => f j-g j)=expectation n f-expectation n g from by
      simp [expectation,mul_sub,sum_sub_distrib]] at h₂
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

def pos (w : J→ℝ) (j : J) := max (w j) 0
def neg (w : J→ℝ) (j : J) := max (-w j) 0

theorem split_signed (w : J→ℝ) (j : J) : pos w j-neg w j=w j := by
  unfold pos neg
  by_cases h : 0≤w j
  · rw [max_eq_left h,max_eq_right (by linarith),sub_zero]
  · rw [max_eq_right (le_of_not_ge h),max_eq_left (by linarith),zero_sub,neg_neg]

theorem split_abs (w : J→ℝ) (j : J) : pos w j+neg w j=|w j| := by
  unfold pos neg
  by_cases h : 0≤w j
  · rw [max_eq_left h,max_eq_right (by linarith),abs_of_nonneg h,add_zero]
  · rw [max_eq_right (le_of_not_ge h),max_eq_left (by linarith),abs_of_nonpos (le_of_not_ge h),zero_add]

theorem split_mass (w : J→ℝ) (zero : (∑ j : J,w j)=0) :
    (∑ j : J,pos w j)=(∑ j : J, |w j|)/2 ∧
    (∑ j : J,neg w j)=(∑ j : J, |w j|)/2 := by
  have plus := sum_congr (show (univ : Finset J)=univ from rfl) (fun j _ => split_abs w j)
  have minus := sum_congr (show (univ : Finset J)=univ from rfl) (fun j _ => split_signed w j)
  rw [sum_add_distrib] at plus
  rw [sum_sub_distrib,zero] at minus
  constructor <;> linarith

theorem sum_div (f : J → ℝ) (c : ℝ) : (∑ j : J, f j)/c=∑ j : J, f j/c := by
  simp only [div_eq_mul_inv,sum_mul]

def normPlus (w : J→ℝ) (j : J) := pos w j / ((∑ i : J,|w i|)/2)
def normMinus (w : J→ℝ) (j : J) := neg w j / ((∑ i : J,|w i|)/2)

theorem norm_probs (w : J→ℝ) (z : (∑ j : J,w j)=0) (h : 0<(∑ j : J,|w j|)) :
    prob (normPlus w) ∧ prob (normMinus w) := by
  have hh : 0<(∑ i : J,|w i|)/2 := by linarith
  obtain ⟨hp,hn⟩ := split_mass w z
  constructor <;> constructor
  · intro j; exact div_nonneg (le_max_right _ _) hh.le
  · simp only [normPlus,←sum_div,hp,div_self hh.ne']
  · intro j; exact div_nonneg (le_max_right _ _) hh.le
  · simp only [normMinus,←sum_div,hn,div_self hh.ne']

theorem norm_difference (w f : J→ℝ) :
    expectation (normPlus w) f-expectation (normMinus w) f =
      expectation w f / ((∑ i : J,|w i|)/2) := by
  rw [←exp_sub_left,expectation,expectation,sum_div]
  apply sum_congr rfl
  intro j _
  simp only [normPlus,normMinus,←sub_div,split_signed,div_mul_eq_mul_div]

/-- Signed annihilation certificates become a pair of genuine probability
laws with identical observables and their exact target difference. -/
theorem indistinguishable {O : Type*} (w f : J→ℝ) (stat : O→J→ℝ)
    (z : (∑ j : J,w j)=0) (h : 0<(∑ j : J,|w j|))
    (vanish : ∀ o, expectation w (stat o)=0) :
    ∃ m n, prob m ∧ prob n ∧
      (∀ o, expectation m (stat o)=expectation n (stat o)) ∧
      expectation m f-expectation n f=expectation w f/((∑ i : J,|w i|)/2) := by
  exact ⟨normPlus w,normMinus w,(norm_probs w z h).1,(norm_probs w z h).2,
    fun o => sub_eq_zero.mp (by rw [norm_difference,vanish,zero_div]),norm_difference w f⟩

#print axioms indistinguishable
#print axioms upper_width
end
end HiddenAtom
