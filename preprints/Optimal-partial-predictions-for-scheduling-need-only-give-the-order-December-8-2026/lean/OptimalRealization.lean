import OptimalDelete
import Cohort

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.Optimal

variable {α : Type} [LinearOrder α]

def optMixedForUnknown (I : Finset α) (x : α → ℝ) (j : α) : ℝ :=
  ∑ i ∈ range I.card, mixed (listSizes I x (i+1)) (x j)
    (if shift i ≤ I.card then listSizes I x (shift i) else 0)

lemma opt_realize_deletion {B : ℕ} {T : Finset α} (hT : T.card=B+1)
    (x : α → ℝ) (j : Fin (B+1)) :
    optMixedForUnknown (T.erase (T.orderEmbOfFin hT j)) x (T.orderEmbOfFin hT j) =
      ∑ i ∈ range B, mixed (deleted (listSizes T x) (j.val+1) (i+1)) (listSizes T x (j.val+1))
        (deleted (listSizes T x) (j.val+1) (alt (B+1) (i+1))) := by
  let u := T.orderEmbOfFin hT j
  have hu : u ∈ T := orderEmbOfFin_mem T hT j
  have hcard : (T.erase u).card = B := by simp [card_erase_of_mem hu,hT]
  unfold optMixedForUnknown
  rw [show (T.erase (T.orderEmbOfFin hT j)).card=B from hcard]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hj : j.val < (ordered T).length := by simp [ordered,hT]
  have hj' : (ordered T)[j.val] = u := (orderEmbOfFin_apply T hT j).symm
  have hlen : ((ordered T).eraseIdx j.val).length = B := by
    have h := List.length_eraseIdx_add_one hj
    have he : (ordered T).length=B+1 := by simp [ordered,hT]
    omega
  have hd (r : ℕ) (hr : r<B) :
      listSizes (T.erase u) x (r+1) = deleted (listSizes T x) (j.val+1) (r+1) := by
    unfold listSizes
    simpa only [hj'] using (ordered_delete_value x hj (by simpa [hlen] using hr))
  have ho := listSizes_eq hT x j
  rw [hd i hi',← ho,alt_succ]
  congr 1
  unfold optCut
  by_cases h : shift i ≤ B
  · rw [if_pos h, min_eq_right (by omega)]
    have hpos : 1 ≤ shift i := (by omega : 1 ≤ i+1).trans (shift_ge i)
    have he : shift i-1+1=shift i := by omega
    have hh := hd (shift i-1) (by omega)
    rw [he] at hh
    exact hh
  · rw [if_neg h,min_eq_left (by omega)]
    unfold deleted
    rw [if_pos (by have h := j.isLt; omega),sizes_zero hT]

lemma envelope_eq' (m : ℕ) (b : ℕ → ℝ) :
    envelope m b = k*orderedMass m b+(2*k-2)*diagonalMass m b := by
  unfold envelope orderedMass diagonalMass
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem opt_cohort {T : Finset α} {B : ℕ} (hT : T.card=B+1)
    (x : α → ℝ) (hx : ∀ i ∈ T, 0 ≤ x i) (ha : Antitone x) :
    (∑ j ∈ T, optMixedForUnknown (T.erase j) x j) ≤
      k*orderedTotal T (fun i j => min (x i) (x j)) +
      (2*k-2)*singletonTotal T x := by
  rw [← index_sum hT]
  simp_rw [opt_realize_deletion hT x]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ range B,
    mixed (deleted (listSizes T x) (j+1) (i+1)) (listSizes T x (j+1))
      (deleted (listSizes T x) (j+1) (alt (B+1) (i+1)))),
    sum_comm, ← ordered_realize hT x hx ha, ← diagonal_realize hT x, ← envelope_eq']
  exact opt_delete_envelope _ _ (sizes_zero hT x)
    (fun i j hi hij hj => sizes_desc hT x hx ha hi hij hj)
    (fun i hi hj => sizes_nonneg hT x hx hi hj)

#print axioms opt_cohort
end RankTransfer.Optimal
