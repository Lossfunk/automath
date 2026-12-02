import Reversible

open scoped BigOperators
namespace EdgeVariance
variable {V : Type*} [Fintype V]

def isKernel (P : V → V → ℝ) : Prop :=
  (∀ x y, 0 ≤ P x y) ∧ ∀ x, ∑ y, P x y = 1

def stationary (π : V → ℝ) (P : V → V → ℝ) : Prop :=
  ∀ f, (∑ x, π x * act P f x) = ∑ x, π x * f x

theorem stationary_of_balance (π : V → ℝ) (P : V → V → ℝ)
    (hb : balance π P) (hp : isKernel P) : stationary π P := by
  intro f
  unfold act
  simp only [Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = ∑ x, π y * (P y x * f y) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← mul_assoc,hb x y,mul_assoc]
    _ = _ := by rw [← Finset.mul_sum,← Finset.sum_mul,hp.2 y,one_mul]

def shift (w : ℕ → ℝ) : ℕ → ℝ := fun i => w (i+1)

def conditionalMean (P A : V → V → ℝ) : ℕ → (ℕ → ℝ) → V → ℝ
  | 0, _, _ => 0
  | n+1, w, x => ∑ y, P x y * (w 0 * A x y + conditionalMean P A n (shift w) y)

def conditionalSecond (P A : V → V → ℝ) : ℕ → (ℕ → ℝ) → V → ℝ
  | 0, _, _ => 0
  | n+1, w, x => ∑ y, P x y *
      ((w 0 * A x y)^2 + 2 * (w 0 * A x y) * conditionalMean P A n (shift w) y +
        conditionalSecond P A n (shift w) y)

theorem conditionalMean_formula (P A : V → V → ℝ) (n : ℕ) (w : ℕ → ℝ) (x : V) :
    conditionalMean P A n w x = ∑ k ∈ Finset.range n, w k * iter P (drift P A) k x := by
  induction n generalizing w x with
  | zero => simp [conditionalMean]
  | succ n ih =>
    rw [conditionalMean,Finset.sum_range_succ']
    simp only [mul_add,Finset.sum_add_distrib]
    have h₀ : (∑ y, P x y * (w 0 * A x y)) = w 0 * iter P (drift P A) 0 x := by
      simp only [iter,drift,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [h₀,add_comm]
    congr 1
    simp only [ih,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp only [shift,iter,act,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring

def oneStepSecond (π : V → ℝ) (P A : V → V → ℝ) : ℝ :=
  ∑ x, ∑ y, π x * P x y * A x y ^ 2

def moment (π : V → ℝ) (P A : V → V → ℝ) (n : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ x, π x * conditionalSecond P A n w x

theorem diag_ge_zero (π : V → ℝ) (P A : V → V → ℝ)
    (hπ : ∀ x, 0 ≤ π x) (hp : isKernel P) : 0 ≤ oneStepSecond π P A :=
  Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ =>
    mul_nonneg (mul_nonneg (hπ x) (hp.1 x y)) (sq_nonneg _)))

theorem moment_zero (π : V → ℝ) (P A : V → V → ℝ) (w : ℕ → ℝ) :
    moment π P A 0 w = 0 := by simp [moment,conditionalSecond]

theorem moment_succ (π : V → ℝ) (P A : V → V → ℝ)
    (hs : stationary π P) (n : ℕ) (w : ℕ → ℝ) :
    moment π P A (n+1) w = (w 0)^2 * oneStepSecond π P A +
      (∑ k ∈ Finset.range n, 2 * w 0 * w (k+1) * edgeLag π P A k) +
      moment π P A n (shift w) := by
  unfold moment
  simp only [conditionalSecond,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  · congr 1
    · unfold oneStepSecond
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    · simp only [conditionalMean_formula,Finset.mul_sum]
      conv_lhs => enter [2, x]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      unfold edgeLag
      simp only [Finset.mul_sum,shift]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
  · simpa only [act,Finset.mul_sum] using hs (conditionalSecond P A n (shift w))

theorem weighted_mean_zero (π : V → ℝ) (P A : V → V → ℝ)
    (hb : balance π P) (ha : ∀ x y, A x y = -(A y x))
    (hs : stationary π P) (n : ℕ) (w : ℕ → ℝ) :
    (∑ x, π x * conditionalMean P A n w x) = 0 := by
  induction n generalizing w with
  | zero => simp [conditionalMean]
  | succ n ih =>
    simp only [conditionalMean,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
    have h₀ : (∑ x, ∑ y, π x * (P x y * (w 0 * A x y))) =
        w 0 * (∑ x, π x * drift P A x) := by
      simp only [drift,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [h₀,edgeMean_eq_zero π P A hb ha,mul_zero,zero_add]
    simpa only [act,Finset.mul_sum,ih] using hs (conditionalMean P A n (shift w))

end EdgeVariance
#print axioms EdgeVariance.moment_succ
#print axioms EdgeVariance.weighted_mean_zero
