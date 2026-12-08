import Polynomial

open scoped BigOperators
open Finset
noncomputable section

namespace Spillover
variable {V : Type*} [Fintype V] [DecidableEq V]

def publishedWeight (N : Finset V) (x : Cube V) : ℝ :=
  let d := (N.card : ℝ)
  let t := (1 + (∑ i ∈ N, sign (x i))/d)/2
  8*d^2/(1-1/d) * (t^2 - (1/4+1/(4*d)) - (t-1/2))

def publishedStatistic (N : V → Finset V) (Y : V → Cube V → ℝ) (x : Cube V) : ℝ :=
  (1/(Fintype.card V : ℝ)) * ∑ i, (Y i x)^2 * publishedWeight (N i) x

def IsLocal (star : Finset V) (f : Cube V → ℝ) : Prop :=
  ∀ x y, (∀ j ∈ star, x j = y j) → f x = f y

theorem fair_graph_variance (N : V → Finset V) (Y : V → Cube V → ℝ) (D : ℕ)
    (hsym : ∀ i j, i ∈ N j ↔ j ∈ N i)
    (hdeg : ∀ i, 2 ≤ (N i).card)
    (hD : ∀ i, (N i).card ≤ D)
    (hy : ∀ i x, |Y i x| ≤ 1)
    (hlocal : ∀ i, IsLocal (insert i (N i)) (Y i)) :
    variance (publishedStatistic N Y) ≤
      (1/(Fintype.card V : ℝ))^2 * ((D+1 : ℕ) : ℝ) *
        ∑ i, 16 * ((N i).card : ℝ)^2 := by
  classical
  let f (i : V) (x : Cube V) := (Y i x)^2 * pairWeight (N i) x
  have hf : ∀ i, IsLocal (insert i (N i)) (f i) := by
    intro i x y h
    dsimp [f]
    rw [hlocal i x y h]
    congr 1
    unfold pairWeight
    congr 1
    apply sum_congr rfl
    intro A hA
    unfold chi
    apply prod_congr rfl
    intro j hj
    rw [h j (mem_insert_of_mem ((mem_powersetCard.mp hA).1 hj))]
  have he : publishedStatistic N Y = fun x => (1/(Fintype.card V : ℝ)) * ∑ i, f i x := by
    funext x
    unfold publishedStatistic
    congr 1
    apply sum_congr rfl
    intro i _
    dsimp [f]
    rw [fairWeight_eq _ (hdeg i)]
    rfl
  have hk (v : V) : ((univ : Finset V).filter (fun i => v ∈ insert i (N i))).card ≤ D+1 := by
    have hc : (univ : Finset V).filter (fun i => v ∈ insert i (N i)) = insert v (N v) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      rw [hsym v i, eq_comm]
    rw [hc]
    have hh := card_insert_le v (N v)
    have hv := hD v
    omega
  have hread := variance_read_bound f (fun i => insert i (N i)) hf (D+1) hk
  have hs : (∑ i, variance (f i)) ≤ ∑ i, 16 * ((N i).card : ℝ)^2 :=
    sum_le_sum fun i _ => bounded_pairVariance (N i) (hdeg i) (Y i) (hy i)
  rw [he, variance_scale, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hread.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))) (sq_nonneg _)

theorem fair_graph_cubic_bound [Nonempty V]
    (N : V → Finset V) (Y : V → Cube V → ℝ) (D : ℕ)
    (hsym : ∀ i j, i ∈ N j ↔ j ∈ N i)
    (hdeg : ∀ i, 2 ≤ (N i).card)
    (hD : ∀ i, (N i).card ≤ D)
    (hy : ∀ i x, |Y i x| ≤ 1)
    (hlocal : ∀ i, IsLocal (insert i (N i)) (Y i)) :
    variance (publishedStatistic N Y) ≤
      16 * ((D:ℝ)+1) * (D:ℝ)^2 / Fintype.card V := by
  have hp : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : (∑ i : V, 16 * ((N i).card : ℝ)^2) ≤
      (Fintype.card V : ℝ) * (16 * (D:ℝ)^2) := by
    calc
      _ ≤ ∑ _ : V, 16 * (D:ℝ)^2 := by
        apply sum_le_sum
        intro i _
        have h : ((N i).card : ℝ) ≤ (D:ℝ) := by exact_mod_cast hD i
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ ((N i).card : ℝ) + (D : ℝ)
          by exact add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  refine (fair_graph_variance N Y D hsym hdeg hD hy hlocal).trans ?_
  refine (mul_le_mul_of_nonneg_left hs ?_).trans ?_
  · exact mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  · push_cast
    exact le_of_eq (by field_simp; ring)

#print axioms Spillover.fair_graph_variance
#print axioms Spillover.fair_graph_cubic_bound

end Spillover
