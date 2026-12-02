import SixEval0
import SixInv0
import SixEval1
import SixInv1
import SixEval2
import SixInv2
import SixEval3
import SixInv3
import SixEval4
import SixInv4
import SixEval5
import SixInv5
import SixEval6
import SixInv6
import SixEval7
import SixInv7
import SixEval8
import SixInv8

open scoped BigOperators
namespace Coverage.Six
set_option maxHeartbeats 3000000
theorem all_rows (i : Fin 33) : evalRow i = values[i.val]?.getD #[] := by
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
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32

theorem all_inverse_rows (i j : Fin 33) : (∑ l : Fin 33, ATable i l * BTable l j) =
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
  · exact invrow21 j
  · exact invrow22 j
  · exact invrow23 j
  · exact invrow24 j
  · exact invrow25 j
  · exact invrow26 j
  · exact invrow27 j
  · exact invrow28 j
  · exact invrow29 j
  · exact invrow30 j
  · exact invrow31 j
  · exact invrow32 j

theorem sample_eq : sampleMinor prog out 32 (fun i => (point i : ZMod 101)) select = ATable := by
  ext i j
  have eq : entry (evalRow i) j.val =
      sampleMinor prog out 32 (fun i => (point i : ZMod 101)) select i j := by
    have h : j.val < ((List.finRange 33).map (sampleMinor prog out 32
      (fun i => (point i : ZMod 101)) select i)).length := by simpa using j.isLt
    simp [evalRow,entry,List.getElem?_eq_getElem h]
  rw [← eq,all_rows]
  rfl
theorem sample_unit_product :
    (sampleMinor prog out 32 (fun i => (point i : ZMod 101)) select) *
      (show Matrix (Fin 33) (Fin 33) (ZMod 101) from BTable) = 1 := by
  rw [sample_eq]
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  exact all_inverse_rows i j
theorem sample_int_det : (sampleMinor prog out 32 point select).det ≠ 0 := by
  apply nonzero_int_det _ (by decide : 1<101) BTable
  rw [cast_sampleMinor]
  exact sample_unit_product
end Coverage.Six
#print axioms Coverage.Six.sample_int_det
