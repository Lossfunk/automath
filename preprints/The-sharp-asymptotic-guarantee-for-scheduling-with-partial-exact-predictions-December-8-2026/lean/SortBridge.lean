import Local
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup

open Finset
noncomputable section
namespace RankTransfer

variable {α : Type} [LinearOrder α]

def ordered (s : Finset α) := s.sort (·≤·)

lemma ordered_erase (s : Finset α) (j : α) : ordered (s.erase j) = (ordered s).erase j := by
  unfold ordered
  apply List.eq_of_perm_of_sorted (r := (· ≤ ·))
  · apply (List.perm_ext_iff_of_nodup (sort_nodup _ _) ((sort_nodup _ _).erase j)).2
    intro k
    rw [mem_sort, (sort_nodup _ _).mem_erase_iff, mem_sort, mem_erase]
  · exact sort_sorted _ _
  · exact (sort_sorted _ _).sublist List.erase_sublist

def valueOf (l : List α) (x : α → ℝ) (r : ℕ) : ℝ :=
  ((l[r-1]?).map x).getD 0

lemma value_get {l : List α} (x : α → ℝ) {i : ℕ} (hi : i < l.length) :
    valueOf l x (i+1) = x (l[i]) := by
  unfold valueOf
  simp [hi]

lemma value_sentinel (l : List α) (x : α → ℝ) :
    valueOf l x (l.length+1) = 0 := by
  unfold valueOf
  simp

lemma delete_value {l : List α} (x : α → ℝ) {j i : ℕ} (hj : j < l.length)
    (hi : i < (l.eraseIdx j).length) :
    valueOf (l.eraseIdx j) x (i+1) =
      deleted (valueOf l x) (j+1) (i+1) := by
  rw [value_get x hi]
  have hm := List.length_eraseIdx_add_one hj
  unfold deleted
  by_cases hji : j ≤ i
  · rw [if_pos (by omega), List.getElem_eraseIdx_of_ge hi hji, value_get x (by omega : i+1<l.length)]
  · rw [if_neg (by omega), List.getElem_eraseIdx_of_lt hi (by omega), value_get x (by omega : i<l.length)]

theorem ordered_delete_value {s : Finset α} (x : α → ℝ) {j i : ℕ}
    (hj : j < (ordered s).length)
    (hi : i < ((ordered s).eraseIdx j).length) :
    valueOf (ordered (s.erase (ordered s)[j])) x (i+1) =
      deleted (valueOf (ordered s) x) (j+1) (i+1) := by
  have hn : (ordered s).Nodup := sort_nodup _ _
  rw [ordered_erase, show (ordered s).erase (ordered s)[j] = (ordered s).eraseIdx j from
    hn.erase_getElem j hj]
  exact delete_value x hj hi

#print axioms ordered_delete_value
end RankTransfer
