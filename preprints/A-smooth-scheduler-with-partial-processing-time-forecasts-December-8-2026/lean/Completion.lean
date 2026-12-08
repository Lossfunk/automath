import Combine

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer

-- Unknown jobs share one attained service-time clock. At each known job's
-- breakpoint, all unknown jobs with size = breakpoint complete first.
-- Known blocks run from lower forecasts to higher forecasts (higher rank first).
def completeKnown (B U : ℕ) (a y b : ℕ → ℝ) (X : ℝ) (i : ℕ) : ℝ :=
    (∑ k ∈ range B, if i≤k then a (k+1) else 0) +
    ∑ j ∈ range U, min (X*breakpoint B y (i+1)) (b (j+1))

def completeUnknown (B U : ℕ) (a y b : ℕ → ℝ) (X : ℝ) (j : ℕ) : ℝ :=
    (∑ k ∈ range U, min (b (k+1)) (b (j+1))) +
    ∑ i ∈ range B, if X*breakpoint B y (i+1) < b (j+1) then a (i+1) else 0

theorem completion_pair_cost (B U : ℕ) (a y b : ℕ → ℝ) (X : ℝ) :
    (∑ i ∈ range B, completeKnown B U a y b X i) +
    (∑ j ∈ range U, completeUnknown B U a y b X j) =
      singletonTotal (range B) (fun i => a (i+1)) +
      singletonTotal (range U) (fun j => b (j+1)) + knownCost B a +
      orderedTotal (range U) (fun i j => min (b (i+1)) (b (j+1))) +
      ∑ j ∈ range U, ∑ i ∈ range B,
        mixed (a (i+1)) (b (j+1)) (X*breakpoint B y (i+1)) := by
  have hk : (∑ i ∈ range B, ∑ k ∈ range B, if i≤k then a (k+1) else 0) =
      singletonTotal (range B) (fun i => a (i+1)) + knownCost B a := by
    rw [sum_comm]
    unfold singletonTotal knownCost
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    have hf : ((range B).filter fun i => i≤k) = range (k+1) := by
      ext i
      simp only [mem_filter,mem_range]
      have hh := mem_range.mp hk
      omega
    rw [event_sum,hf,card_range]
    push_cast
    ring
  have hu : (∑ j ∈ range U, ∑ k ∈ range U, min (b (k+1)) (b (j+1))) =
      singletonTotal (range U) (fun j => b (j+1)) +
        orderedTotal (range U) (fun i j => min (b (i+1)) (b (j+1))) := by
    unfold singletonTotal orderedTotal
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [← sum_erase_add (range U) (fun k => min (b (k+1)) (b (j+1))) hj, min_self, add_comm]
    apply congrArg ((b (j+1))+·)
    apply sum_congr rfl
    intro k _
    exact min_comm _ _
  unfold completeKnown completeUnknown mixed
  simp only [sum_add_distrib]
  rw [hk,hu,sum_comm (s := range B) (t := range U)]
  ring

#print axioms completion_pair_cost
end RankTransfer
