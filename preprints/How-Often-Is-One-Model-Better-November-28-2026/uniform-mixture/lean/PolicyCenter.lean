import PolicySelector

noncomputable section
open scoped BigOperators
namespace UniformPolicy

variable {X : Type*} [Fintype X]

def meanCurve (p : X → ℝ) (f : X → ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ x,p x*f x t

def maxSquared (L : ℕ) (f : ℕ → ℝ) : ℝ :=
  (Finset.range (L+1)).sup' ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (fun t => f t^2)

theorem centerSq_le_ghost (p : X → ℝ) (hp : ∀ x,0≤p x) (hn : (∑ x,p x)=1)
    (f : X → ℕ → ℝ) (L : ℕ) (x : X) :
    maxSquared L (fun t => f x t-meanCurve p f t) ≤
      ∑ y,p y*maxSquared L (fun t => f x t-f y t) := by
  apply Finset.sup'_le
  intro t ht
  have h : (f x t-meanCurve p f t) = ∑ y,p y*(f x t-f y t) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hn,one_mul,meanCurve]
  change (f x t-meanCurve p f t)^2 ≤ _
  rw [h]
  apply (jensen_sq p (fun y => f x t-f y t) hp hn).trans
  apply Finset.sum_le_sum
  intro y _
  unfold maxSquared
  exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun u => (f x u-f y u)^2) ht) (hp y)

theorem averaged_center_le_ghost (p : X → ℝ) (hp : ∀ x,0≤p x)
    (hn : (∑ x,p x)=1) (f : X → ℕ → ℝ) (L : ℕ) :
    (∑ x,p x*maxSquared L (fun t => f x t-meanCurve p f t)) ≤
      ∑ x,p x*∑ y,p y*maxSquared L (fun t => f x t-f y t) := by
  apply Finset.sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (centerSq_le_ghost p hp hn f L x) (hp x)

end UniformPolicy
#print axioms UniformPolicy.averaged_center_le_ghost

