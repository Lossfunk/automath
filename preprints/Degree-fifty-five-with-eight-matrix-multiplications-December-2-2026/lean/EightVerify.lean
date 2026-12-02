import EightEval0
import EightInv0
import EightEval1
import EightInv1
import EightEval2
import EightInv2
import EightEval3
import EightInv3
import EightEval4
import EightInv4
import EightEval5
import EightInv5
import EightEval6
import EightInv6
import EightEval7
import EightInv7
import EightEval8
import EightInv8
import EightEval9
import EightInv9
import EightEval10
import EightInv10
import EightEval11
import EightInv11
import EightEval12
import EightInv12
import EightEval13
import EightInv13

open scoped BigOperators
namespace Coverage.Eight
set_option maxHeartbeats 3000000
theorem all_rows (i : Fin 56) : evalRow i = values[i.val]?.getD #[] := by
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
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55

theorem all_inverse_rows (i j : Fin 56) : (∑ l : Fin 56, ATable i l * BTable l j) =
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
  · exact invrow33 j
  · exact invrow34 j
  · exact invrow35 j
  · exact invrow36 j
  · exact invrow37 j
  · exact invrow38 j
  · exact invrow39 j
  · exact invrow40 j
  · exact invrow41 j
  · exact invrow42 j
  · exact invrow43 j
  · exact invrow44 j
  · exact invrow45 j
  · exact invrow46 j
  · exact invrow47 j
  · exact invrow48 j
  · exact invrow49 j
  · exact invrow50 j
  · exact invrow51 j
  · exact invrow52 j
  · exact invrow53 j
  · exact invrow54 j
  · exact invrow55 j

theorem sample_eq : sampleMinor prog out 55 (fun i => (point i : ZMod 101)) select = ATable := by
  ext i j
  have eq : entry (evalRow i) j.val =
      sampleMinor prog out 55 (fun i => (point i : ZMod 101)) select i j := by
    have h : j.val < ((List.finRange 56).map (sampleMinor prog out 55
      (fun i => (point i : ZMod 101)) select i)).length := by simpa using j.isLt
    simp [evalRow,entry,List.getElem?_eq_getElem h]
  rw [← eq,all_rows]
  rfl
theorem sample_unit_product :
    (sampleMinor prog out 55 (fun i => (point i : ZMod 101)) select) *
      (show Matrix (Fin 56) (Fin 56) (ZMod 101) from BTable) = 1 := by
  rw [sample_eq]
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  exact all_inverse_rows i j
theorem sample_int_det : (sampleMinor prog out 55 point select).det ≠ 0 := by
  apply nonzero_int_det _ (by decide : 1<101) BTable
  rw [cast_sampleMinor]
  exact sample_unit_product
end Coverage.Eight
#print axioms Coverage.Eight.sample_int_det
