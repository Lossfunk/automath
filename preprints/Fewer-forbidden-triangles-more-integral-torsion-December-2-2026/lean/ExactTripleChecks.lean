import Mathlib.Tactic.IntervalCases
import ExactTripleBatch0
import ExactTripleBatch1
import ExactTripleBatch2
import ExactTripleBatch3
import ExactTripleBatch4
import ExactTripleBatch5

namespace ExactTriple
open TriangleCertified
theorem allChecks (j : Nat) (hj : j ∈ board.positions) : coreCheck board compressedFast j=true := by
  have h : j < 42 := List.mem_range.mp hj
  interval_cases j
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check37
  · exact check38
  · exact check39
  · exact check40
  · exact check41

end ExactTriple
