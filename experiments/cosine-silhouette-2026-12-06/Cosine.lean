import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

/-- Summing inner products to the members of a cluster is exactly the inner
product against the sum of its member vectors, in any dimension. -/
theorem cluster_dot {I D : Type} (rows : Finset I) (dims : Finset D)
    (x : D → ℝ) (y : I → D → ℝ) :
    (∑ i ∈ rows, ∑ d ∈ dims, x d * y i d) =
      ∑ d ∈ dims, x d * (∑ i ∈ rows, y i d) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  exact (Finset.mul_sum ..).symm

/-- After normalization, including the zero-vector convention on distinct
observations, cosine distance is 1 - dot. -/
theorem cluster_cosine_sum {I D : Type} (rows : Finset I) (dims : Finset D)
    (x : D → ℝ) (y : I → D → ℝ) :
    (∑ i ∈ rows, (1 - (∑ d ∈ dims, x d * y i d))) =
      (rows.card : ℝ) - ∑ d ∈ dims, x d * (∑ i ∈ rows, y i d) := by
  rw [Finset.sum_sub_distrib, cluster_dot]
  simp

/-- Even for a zero row, use the ordinary distinct-row convention but explicitly
remove its self term. The leave-one-out denominator is the remaining count. -/
theorem drop_self (n own sum : ℝ) :
    (n - sum) - (1 - own) = (n - 1) - (sum - own) := by ring

theorem competitor (meanDot₁ meanDot₂ : ℝ) :
    1 - meanDot₁ ≤ 1 - meanDot₂ ↔ meanDot₂ ≤ meanDot₁ := by
  simpa using (sub_le_sub_iff_left (1 : ℝ) :
    1 - meanDot₁ ≤ 1 - meanDot₂ ↔ meanDot₂ ≤ meanDot₁)

#print axioms cluster_dot
#print axioms cluster_cosine_sum
#print axioms drop_self
#print axioms competitor

/-- With at least two members, a zero vector is distance 1 from every *other*
member. Including its spurious distance 1 to itself yields silhouette -1/n. -/
theorem zero_row_spurious (n : ℝ) (hn : 1 < n) :
    (1 - n / (n-1)) / (n / (n-1)) = -1/n := by
  have h₁ : n - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hn)
  have h₂ : n ≠ 0 := ne_of_gt (lt_trans zero_lt_one hn)
  field_simp
  ring
#print axioms zero_row_spurious
