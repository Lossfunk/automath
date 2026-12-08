import OptimalLift
import Delete

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.Optimal
open RankTransfer

theorem opt_delete_envelope (B : ℕ) (b : ℕ → ℝ)
    (hz : b (B+2) = 0)
    (hb : ∀ i k : ℕ, 1 ≤ i → i ≤ k → k ≤ B+2 → b k ≤ b i)
    (hp : ∀ i : ℕ, 1 ≤ i → i ≤ B+2 → 0 ≤ b i) :
    (∑ i ∈ range B, ∑ j ∈ range (B+1),
      mixed (deleted b (j+1) (i+1)) (b (j+1)) (deleted b (j+1) (alt (B+1) (i+1)))) ≤
      envelope (B+1) b := by
  apply le_trans _ (cert_bound_sorted B b hz (fun i hi hi' => hb i (i+1) hi (by omega) (by omega)))
  unfold cert
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  rw [row, ← upper_sum (cut_ge (by omega)) (cut_le _ _)]
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  exact mixed_le_upper (by omega) (by omega) (by omega)
    (cut_ge (by omega)) (cut_le _ _) hb hp

#print axioms opt_delete_envelope
end RankTransfer.Optimal
