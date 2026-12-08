import Realization
import Mathlib.Algebra.BigOperators.Fin

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer

variable {α : Type} [LinearOrder α]

lemma ordered_size {T : Finset α} {m : ℕ} (hT : T.card=m) : (ordered T).length = m := by
  simp [ordered,hT]

lemma sizes_zero {T : Finset α} {m : ℕ} (hT : T.card=m) (x : α → ℝ) :
    listSizes T x (m+1)=0 := by
  have h := ordered_size hT
  unfold listSizes
  rw [← h,value_sentinel]

lemma sizes_nonneg {T : Finset α} {m : ℕ} (hT : T.card=m) (x : α → ℝ)
    (hx : ∀ i ∈ T, 0 ≤ x i) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ m+1) :
    0 ≤ listSizes T x j := by
  by_cases hh : j ≤ m
  · let i : Fin m := ⟨j-1,by omega⟩
    have he : i.val+1=j := by dsimp [i]; omega
    rw [← he,listSizes_eq hT x i]
    exact hx _ (orderEmbOfFin_mem _ _ _)
  · have he : j=m+1 := by omega
    rw [he,sizes_zero hT]
    
lemma sizes_desc {T : Finset α} {m : ℕ} (hT : T.card=m) (x : α → ℝ)
    (hx : ∀ i ∈ T, 0 ≤ x i) (ha : Antitone x) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i≤j) (hj : j≤m+1) :
    listSizes T x j ≤ listSizes T x i := by
  by_cases hh : j ≤ m
  · let i' : Fin m := ⟨i-1,by omega⟩
    let j' : Fin m := ⟨j-1,by omega⟩
    have hi' : i'.val+1=i := by dsimp [i']; omega
    have hj' : j'.val+1=j := by dsimp [j']; omega
    rw [← hi', ← hj',listSizes_eq hT x i',listSizes_eq hT x j']
    exact ha ((T.orderEmbOfFin hT).monotone (show i'≤j' from Nat.sub_le_sub_right hij 1))
  · have he : j=m+1 := by omega
    rw [he,sizes_zero hT]
    apply sizes_nonneg hT _ hx hi (by omega)

lemma diagonal_realize {T : Finset α} {m : ℕ} (hT : T.card=m) (x : α → ℝ) :
    diagonalMass m (listSizes T x) = singletonTotal T x := by
  unfold diagonalMass singletonTotal
  rw [← Fin.sum_univ_eq_sum_range (fun i => listSizes T x (i+1)) m]
  simp_rw [listSizes_eq hT x]
  exact index_sum hT x

lemma ordered_realize {T : Finset α} {m : ℕ} (hT : T.card=m) (x : α → ℝ)
    (hx : ∀ i ∈ T, 0 ≤ x i) (ha : Antitone x) :
    orderedMass m (listSizes T x) = orderedTotal T (fun i j => min (x i) (x j)) := by
  have hg : cross (fun i : Fin m => listSizes T x (i.val+1)) (fun i => listSizes T x (i.val+1)) =
      orderedMass m (listSizes T x) + diagonalMass m (listSizes T x) :=
    cross_eq_sorted m _ (fun i j hij hj => sizes_desc hT x hx ha (by omega) (by omega) (by omega))
  have hh : cross (fun i : Fin m => listSizes T x (i.val+1)) (fun i => listSizes T x (i.val+1)) =
      orderedTotal T (fun i j => min (x i) (x j)) + singletonTotal T x := by
    unfold cross orderedTotal singletonTotal
    rw [← sum_add_distrib]
    simp_rw [listSizes_eq hT x]
    have ht (i : Fin m) :
        (∑ j : Fin m, min (x (T.orderEmbOfFin hT i)) (x (T.orderEmbOfFin hT j))) =
          ∑ j ∈ T, min (x (T.orderEmbOfFin hT i)) (x j) :=
      index_sum hT (fun j => min (x (T.orderEmbOfFin hT i)) (x j))
    simp_rw [ht]
    rw [index_sum hT (fun i => ∑ j ∈ T, min (x i) (x j))]
    apply sum_congr rfl
    intro i hi
    rw [← sum_erase_add T (fun j => min (x i) (x j)) hi,min_self]
  rw [diagonal_realize hT] at hg
  linarith

theorem exact_cohort {T : Finset α} {B : ℕ} (hT : T.card=B+1)
    (x : α → ℝ) (hx : ∀ i ∈ T, 0 ≤ x i) (ha : Antitone x)
    {X : ℝ} (hX : 1 ≤ X) (hX' : X ≤ 51/50) :
    (∑ j ∈ T, mixedForUnknown (T.erase j) x j X) ≤
      (187/125)*orderedTotal T (fun i j => min (x i) (x j)) +
      (901/1000)*singletonTotal T x := by
  rw [← index_sum hT]
  simp_rw [realize_deletion hT x X]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ range B, raisedCost (B+1) (listSizes T x) X (i+1) (j+1)),
      sum_comm, ← ordered_realize hT x hx ha, ← diagonal_realize hT x]
  exact local_bound _ (sizes_zero hT x)
    (fun i j hi hij hj => sizes_desc hT x hx ha hi hij hj)
    (fun i hi hj => sizes_nonneg hT x hx hi hj) hX hX'

#print axioms exact_cohort
end RankTransfer
