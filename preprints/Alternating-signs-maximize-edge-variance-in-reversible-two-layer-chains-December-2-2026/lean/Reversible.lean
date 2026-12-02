import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace EdgeVariance

variable {V : Type*} [Fintype V]

def dot (π : V → ℝ) (f g : V → ℝ) : ℝ :=
  ∑ x, π x * (f x * g x)

def act (P : V → V → ℝ) (f : V → ℝ) (x : V) : ℝ :=
  ∑ y, P x y * f y

def iter (P : V → V → ℝ) (g : V → ℝ) : ℕ → V → ℝ
  | 0 => g
  | n+1 => act P (iter P g n)

def drift (P A : V → V → ℝ) : V → ℝ :=
  fun x => ∑ y, P x y * A x y

def edgeLag (π : V → ℝ) (P A : V → V → ℝ) (k : ℕ) : ℝ :=
  ∑ x, ∑ y, π x * P x y * A x y * iter P (drift P A) k y

def balance (π : V → ℝ) (P : V → V → ℝ) : Prop :=
  ∀ x y, π x * P x y = π y * P y x

theorem incoming_drift (π : V → ℝ) (P A : V → V → ℝ)
    (hb : balance π P) (ha : ∀ x y, A x y = -(A y x)) (y : V) :
    (∑ x, π x * P x y * A x y) = -(π y * drift P A y) := by
  unfold drift
  rw [Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [hb x y,ha x y]
  ring

theorem edgeLag_eq (π : V → ℝ) (P A : V → V → ℝ)
    (hb : balance π P) (ha : ∀ x y, A x y = -(A y x)) (k : ℕ) :
    edgeLag π P A k = -dot π (drift P A) (iter P (drift P A) k) := by
  unfold edgeLag dot
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.sum_mul,incoming_drift π P A hb ha]
  ring

theorem edgeMean_eq_zero (π : V → ℝ) (P A : V → V → ℝ)
    (hb : balance π P) (ha : ∀ x y, A x y = -(A y x)) :
    (∑ x, π x * drift P A x) = 0 := by
  let a := ∑ x, π x * drift P A x
  have h : a = -a := calc
    a = ∑ x, ∑ y, π x * P x y * A x y := by
      unfold a drift
      simp only [Finset.mul_sum,mul_assoc]
    _ = ∑ y, ∑ x, π x * P x y * A x y := Finset.sum_comm
    _ = -a := by
      unfold a
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro y _
      exact incoming_drift π P A hb ha y
  linarith

theorem dot_act (π : V → ℝ) (P : V → V → ℝ) (hb : balance π P)
    (f g : V → ℝ) : dot π f (act P g) = dot π (act P f) g := by
  unfold dot act
  calc
    _ = ∑ x, ∑ y, π x * P x y * f x * g y := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = ∑ y, ∑ x, π x * P x y * f x * g y := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      simp only [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [hb x y]
      ring

theorem iter_add (P : V → V → ℝ) (g : V → ℝ) (m n : ℕ) :
    iter P g (m+n) = iter P (iter P g n) m := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
    rw [Nat.succ_add,iter,iter,ih]

theorem dot_iter (π : V → ℝ) (P : V → V → ℝ) (hb : balance π P)
    (f g : V → ℝ) (k : ℕ) : dot π f (iter P g k) = dot π (iter P f k) g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [iter,dot_act π P hb,ih]
    have h := iter_add P f k 1
    exact congrArg (fun u => dot π u g) h.symm

theorem even_power_nonneg (π : V → ℝ) (P : V → V → ℝ) (hb : balance π P)
    (hp : ∀ x, 0 ≤ π x) (g : V → ℝ) (k : ℕ) :
    0 ≤ dot π g (iter P g (k+k)) := by
  rw [iter_add,dot_iter π P hb]
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hp x) (mul_self_nonneg _))

def switches (P : V → V → ℝ) (side : V → Bool) : Prop :=
  ∀ x y, side x = side y → P x y = 0

theorem iter_vanishes (P : V → V → ℝ) (side : V → Bool) (hP : switches P side)
    (g : V → ℝ) (s : Bool) (hg : ∀ x, side x = s → g x = 0)
    (k : ℕ) :
    (∀ x, side x = s → iter P g (k+k) x = 0) ∧
    (∀ x, side x = !s → iter P g (k+k+1) x = 0) := by
  have advance (r : Bool) (f : V → ℝ) (hf : ∀ x, side x = r → f x = 0) :
      ∀ x, side x = !r → act P f x = 0 := by
    intro x hx
    apply Finset.sum_eq_zero
    intro y _
    by_cases he : side y = side x
    · rw [hP x y he.symm,zero_mul]
    · have hr : side y = r := by
        cases r <;> cases hs : side y <;> simp_all
      rw [hf y hr,mul_zero]
  induction k with
  | zero =>
    exact ⟨hg,advance s g hg⟩
  | succ k ih =>
    have h : ∀ x, side x = s → act P (iter P g (k+k+1)) x = 0 := by
      simpa using advance (!s) (iter P g (k+k+1)) ih.2
    have he : k.succ+k.succ = (k+k+1)+1 := by omega
    rw [he]
    exact ⟨h,advance s _ h⟩

theorem odd_power_zero (π : V → ℝ) (P : V → V → ℝ)
    (side : V → Bool) (hP : switches P side)
    (g : V → ℝ) (s : Bool) (hg : ∀ x, side x = s → g x = 0)
    (k : ℕ) : dot π g (iter P g (k+k+1)) = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  by_cases he : side x = s
  · simp [hg x he]
  · have hn : side x = !s := by cases s <;> cases hx : side x <;> simp_all
    simp [(iter_vanishes P side hP g s hg k).2 x hn]

theorem lag_offdiagonal (π : V → ℝ) (P A : V → V → ℝ)
    (hb : balance π P) (ha : ∀ x y, A x y = -(A y x))
    (hp : ∀ x, 0 ≤ π x) (side : V → Bool) (hP : switches P side)
    (s : Bool) (hg : ∀ x, side x = s → drift P A x = 0) (k : ℕ) :
    edgeLag π P A (k+k) ≤ 0 ∧ edgeLag π P A (k+k+1) = 0 := by
  constructor
  · rw [edgeLag_eq π P A hb ha]
    exact neg_nonpos.mpr (even_power_nonneg π P hb hp _ _)
  · rw [edgeLag_eq π P A hb ha,odd_power_zero π P side hP _ s hg,neg_zero]

end EdgeVariance
#print axioms EdgeVariance.lag_offdiagonal
#print axioms EdgeVariance.edgeMean_eq_zero
