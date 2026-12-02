import Reflected
import Gradient
import Conductance

open scoped BigOperators
namespace EdgeVariance.Reflected
variable {m : ℕ}

def level (x : State m) : ℝ := (x.val:ℝ)

noncomputable def endpointSecond (m n : ℕ) : ℝ :=
  ∑ x : State m, pi x * iter P (fun y => (level y-level x)^2) n x

theorem endpointSecond_bound (hm : 0 < m) (n : ℕ) :
    endpointSecond m n ≤ 4*(m:ℝ)^2 := by
  apply endpoint_bounded pi P (kernel hm) pi_nonneg (pi_sum hm) level
  intro x y
  have hx : (x.val:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast (show x.val ≤ 2*m from by have h := x.isLt; omega)
  have hy : (y.val:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast (show y.val ≤ 2*m from by have h := y.isLt; omega)
  have hx₀ : (0:ℝ) ≤ x.val := by positivity
  have hy₀ : (0:ℝ) ≤ y.val := by positivity
  unfold level
  nlinarith [mul_nonneg
    (by linarith : 0 ≤ 2*(m:ℝ)-((y.val:ℝ)-x.val))
    (by linarith : 0 ≤ 2*(m:ℝ)+((y.val:ℝ)-x.val))]

theorem reflected_exact (hm : 0<m) (n : ℕ) (w : ℕ → ℝ) (hw : ∀ i, |w i|≤1) :
    actualVariance (pi (m:=m)) P increment n w ≤ 2*(n:ℝ)-endpointSecond m n ∧
    actualVariance (pi (m:=m)) P increment n (alternating 1) = 2*(n:ℝ)-endpointSecond m n := by
  have h := worst_stationary_reflection hm n w hw
  have he : actualVariance (pi (m:=m)) P increment n (fun _=>1) = endpointSecond m n :=
    flat_variance_of_gradient pi P (kernel hm) balanced level n
  rw [he] at h
  exact ⟨h.1.trans_eq h.2,h.2⟩

def binaryWeight (u v : ℕ → Bool) : ℕ → ℝ :=
  fun i => (if u i then 1 else 0)+(if v i then 1 else 0)-1

theorem binaryWeight_bound (u v : ℕ → Bool) (i : ℕ) : |binaryWeight u v i|≤1 := by
  cases hu : u i <;> cases hv : v i <;> simp [binaryWeight,hu,hv] <;> norm_num

theorem binaryWeight_alternating :
    binaryWeight (fun i => decide (i%2=0)) (fun i => decide (i%2=0)) = alternating 1 := by
  funext i
  by_cases h : i%2=0 <;> simp [binaryWeight,alternating,h] <;> norm_num

/-- Centered, inverse-probability contribution minus the individual effect,
for assignment plus or minus and two potential binary outcomes. -/
theorem centered_HT_step (sign u v : Bool) :
    (if sign then 2*(if u then (1:ℝ) else 0)-1 else 1-2*(if v then (1:ℝ) else 0)) -
      ((if u then (1:ℝ) else 0)-(if v then (1:ℝ) else 0)) =
    (if sign then (1:ℝ) else -1) *
      ((if u then (1:ℝ) else 0)+(if v then (1:ℝ) else 0)-1) := by
  cases sign <;> cases u <;> cases v <;> norm_num

noncomputable def centeredHTVariance (m n : ℕ) (u v : ℕ → Bool) : ℝ :=
  actualVariance (pi (m:=m)) P increment n (binaryWeight u v) / (n:ℝ)^2

theorem sharp_centered_HT (hm : 0<m) (n : ℕ) (u v : ℕ → Bool) :
    centeredHTVariance m n u v ≤ (2*(n:ℝ)-endpointSecond m n)/(n:ℝ)^2 ∧
    centeredHTVariance m n (fun i => decide (i%2=0)) (fun i => decide (i%2=0)) =
      (2*(n:ℝ)-endpointSecond m n)/(n:ℝ)^2 := by
  have h := reflected_exact hm n (binaryWeight u v) (binaryWeight_bound u v)
  unfold centeredHTVariance
  constructor
  · exact div_le_div_of_nonneg_right h.1 (sq_nonneg _)
  · rw [binaryWeight_alternating,h.2]

end EdgeVariance.Reflected
#print axioms EdgeVariance.Reflected.reflected_exact
#print axioms EdgeVariance.Reflected.sharp_centered_HT
#print axioms EdgeVariance.Reflected.endpointSecond_bound
