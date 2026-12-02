import FiveEval0
import FiveInv0
import FiveEval1
import FiveInv1
import FiveEval2
import FiveInv2
import FiveEval3
import FiveInv3
import FiveEval4
import FiveInv4
import FiveEval5
import FiveInv5

open scoped BigOperators
namespace Coverage.Five
set_option maxHeartbeats 3000000
theorem all_rows (i : Fin 21) : evalRow i = values[i.val]?.getD #[] := by
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20

theorem all_inverse_rows (i j : Fin 21) : (∑ l : Fin 21, ATable i l * BTable l j) =
    (if i=j then 1 else 0) := by
  fin_cases i
  · exact invrow0 j
  · exact invrow1 j
  · exact invrow2 j
  · exact invrow3 j
  · exact invrow4 j
  · exact invrow5 j
  · exact invrow6 j
  · exact invrow7 j
  · exact invrow8 j
  · exact invrow9 j
  · exact invrow10 j
  · exact invrow11 j
  · exact invrow12 j
  · exact invrow13 j
  · exact invrow14 j
  · exact invrow15 j
  · exact invrow16 j
  · exact invrow17 j
  · exact invrow18 j
  · exact invrow19 j
  · exact invrow20 j

theorem sample_eq : sampleMinor prog out 20 (fun i => (point i : ZMod 101)) select = ATable := by
  ext i j
  have eq : entry (evalRow i) j.val =
      sampleMinor prog out 20 (fun i => (point i : ZMod 101)) select i j := by
    have h : j.val < ((List.finRange 21).map (sampleMinor prog out 20
      (fun i => (point i : ZMod 101)) select i)).length := by simpa using j.isLt
    simp [evalRow,entry,List.getElem?_eq_getElem h]
  rw [← eq,all_rows]
  rfl
theorem sample_unit_product :
    (sampleMinor prog out 20 (fun i => (point i : ZMod 101)) select) *
      (show Matrix (Fin 21) (Fin 21) (ZMod 101) from BTable) = 1 := by
  rw [sample_eq]
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  exact all_inverse_rows i j
theorem sample_int_det : (sampleMinor prog out 20 point select).det ≠ 0 := by
  apply nonzero_int_det _ (by decide : 1<101) BTable
  rw [cast_sampleMinor]
  exact sample_unit_product
end Coverage.Five
#print axioms Coverage.Five.sample_int_det
