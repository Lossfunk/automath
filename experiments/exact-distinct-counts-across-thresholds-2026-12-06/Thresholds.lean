import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.WithBot

open scoped BigOperators
namespace DistinctThreshold

def peak (xs : List (WithBot ℤ)) : WithBot ℤ := xs.foldr max ⊥

theorem peak_reaches (xs : List (WithBot ℤ)) (t : ℤ) :
    (↑t : WithBot ℤ) ≤ peak xs ↔ ∃ x ∈ xs, (↑t : WithBot ℤ) ≤ x := by
  induction xs with
  | nil => simp [peak]
  | cons a xs ih =>
      simp only [peak, List.foldr_cons, le_max_iff, List.mem_cons]
      change ((↑t : WithBot ℤ) ≤ a ∨ (↑t : WithBot ℤ) ≤ peak xs) ↔ _
      rw [ih]; aesop

theorem distinct_set_eq {K : Type*} (scores : K → List (WithBot ℤ)) (t : ℤ) :
    {k : K | ∃ x ∈ scores k, (↑t : WithBot ℤ) ≤ x} =
    {k : K | (↑t : WithBot ℤ) ≤ peak (scores k)} := by
  ext k
  exact (peak_reaches (scores k) t).symm

def bucket (lo step last x : ℤ) : ℤ :=
  if x < lo then -1 else min last ((x-lo)/step)

theorem bucket_reaches (lo step last x t : ℤ)
    (hs : 0 < step) (ht : 0 ≤ t) (hlast : t ≤ last) :
    t ≤ bucket lo step last x ↔ lo + t*step ≤ x := by
  unfold bucket
  split
  · rename_i hb
    have hn : 0 ≤ t*step := mul_nonneg ht hs.le
    omega
  · rw [le_min_iff]
    have hi : t ≤ (x-lo)/step ↔ t*step ≤ x-lo := Int.le_ediv_iff_mul_le hs
    omega

set_option linter.unusedVariables false in
theorem sum_by_buckets {K J : Type*} [DecidableEq K] [DecidableEq J]
    (s : Finset K) (bucket : K → J) (js : Finset J)
    (h : ∀ k ∈ s, bucket k ∈ js) (w : J → ℕ) :
    (∑ k ∈ s, w (bucket k)) = ∑ j ∈ js, (∑ k ∈ s.filter (fun k => bucket k = j), w j) := by
  calc
    _ = ∑ j ∈ js, (∑ k ∈ s.filter (fun k => bucket k = j), w (bucket k)) :=
      (Finset.sum_fiberwise_of_maps_to h (fun k => w (bucket k))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k hk
      rw [(Finset.mem_filter.mp hk).2]

#print axioms peak_reaches
#print axioms distinct_set_eq
#print axioms bucket_reaches
#print axioms sum_by_buckets

/-- A second threshold must be witnessed by a row that already meets the first.
    Taking two independent maxima is not in general sound. -/
theorem joint_threshold (xs : List (WithBot ℤ × WithBot ℤ)) (t u : ℤ) :
    (↑u : WithBot ℤ) ≤ peak ((xs.filter (fun z => (↑t : WithBot ℤ) ≤ z.1)).map Prod.snd) ↔
      ∃ z ∈ xs, (↑t : WithBot ℤ) ≤ z.1 ∧ (↑u : WithBot ℤ) ≤ z.2 := by
  rw [peak_reaches]
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨y,⟨z,⟨h,ht⟩,rfl⟩,hu⟩
    exact ⟨z,h,of_decide_eq_true ht,hu⟩
  · rintro ⟨z,h,ht,hu⟩
    exact ⟨z.2,⟨z,⟨h,decide_eq_true ht⟩,rfl⟩,hu⟩

#print axioms joint_threshold

theorem joint_distinct_set_eq {K : Type*}
    (scores : K → List (WithBot ℤ × WithBot ℤ)) (t u : ℤ) :
    {k : K | ∃ z ∈ scores k, (↑t : WithBot ℤ) ≤ z.1 ∧ (↑u : WithBot ℤ) ≤ z.2} =
      {k : K | (↑u : WithBot ℤ) ≤ peak (((scores k).filter (fun z => (↑t : WithBot ℤ) ≤ z.1)).map Prod.snd)} := by
  ext k
  exact (joint_threshold (scores k) t u).symm

theorem independent_maxima_fail :
    let events : List (ℤ × ℤ) := [(1,0),(0,1)]
    (∃ z ∈ events, 1 ≤ z.1) ∧ (∃ z ∈ events, 1 ≤ z.2) ∧
      ¬(∃ z ∈ events, 1 ≤ z.1 ∧ 1 ≤ z.2) := by
  simp

#print axioms joint_distinct_set_eq
#print axioms independent_maxima_fail
end DistinctThreshold
