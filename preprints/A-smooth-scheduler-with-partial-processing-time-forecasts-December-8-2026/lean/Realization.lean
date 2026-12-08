import SortBridge
import Expect
import Breakpoint

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer

variable {α : Type} [LinearOrder α]

def listSizes (T : Finset α) (x : α → ℝ) : ℕ → ℝ := valueOf (ordered T) x

def mixedForUnknown (I : Finset α) (x : α → ℝ) (j : α) (X : ℝ) : ℝ :=
  ∑ i ∈ range I.card,
    mixed (listSizes I x (i+1)) (x j) (X*breakpoint I.card (listSizes I x) (i+1))

lemma index_sum {m : ℕ} {T : Finset α} (hT : T.card=m) (f : α → ℝ) :
    (∑ i : Fin m, f (T.orderEmbOfFin hT i)) = ∑ j ∈ T, f j := by
  rw [← sum_image (T.orderEmbOfFin hT).injective.injOn, image_orderEmbOfFin_univ]

lemma listSizes_eq {m : ℕ} {T : Finset α} (hT : T.card=m) (x : α → ℝ) (i : Fin m) :
    listSizes T x (i.val+1) = x (T.orderEmbOfFin hT i) := by
  rw [listSizes, value_get x (by simpa [ordered,hT] using i.isLt), orderEmbOfFin_apply]
  rfl

lemma realize_deletion {B : ℕ} {T : Finset α} (hT : T.card=B+1)
    (x : α → ℝ) (X : ℝ) (j : Fin (B+1)) :
    mixedForUnknown (T.erase (T.orderEmbOfFin hT j)) x (T.orderEmbOfFin hT j) X =
      ∑ i ∈ range B, raisedCost (B+1) (listSizes T x) X (i+1) (j.val+1) := by
  let u := T.orderEmbOfFin hT j
  have hu : u ∈ T := orderEmbOfFin_mem T hT j
  have hcard : (T.erase u).card = B := by simp [card_erase_of_mem hu,hT]
  unfold mixedForUnknown
  rw [show (T.erase (T.orderEmbOfFin hT j)).card=B from hcard]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hj : j.val < (ordered T).length := by simpa [ordered,hT] using j.isLt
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
  rw [hd i hi',← ho]
  unfold breakpoint raisedCost
  congr 2
  rw [hd i hi']
  unfold anchorValue cut
  by_cases h : anchor (i+1) ≤ B
  · rw [if_pos h, min_eq_right (by omega)]
    have hpos : 1 ≤ anchor (i+1) := (by omega : 1 ≤ i+1).trans (anchor_ge _)
    have he : anchor (i+1)-1+1=anchor (i+1) := by omega
    have hh := hd (anchor (i+1)-1) (by omega)
    rw [he] at hh
    rw [hh]
  · rw [if_neg h,min_eq_left (by omega)]
    have hzero : listSizes T x (B+1+1)=0 := by
      have hl : (ordered T).length=B+1 := by simp [ordered,hT]
      unfold listSizes
      rw [← hl,value_sentinel]
    rw [show deleted (listSizes T x) (j.val+1) (B+1)=0 by
      unfold deleted
      rw [if_pos (by have h := j.isLt; omega),hzero]]

#print axioms realize_deletion
end RankTransfer
