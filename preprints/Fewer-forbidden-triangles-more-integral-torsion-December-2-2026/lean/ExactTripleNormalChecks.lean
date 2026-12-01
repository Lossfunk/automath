import ExactTripleSetup
import ExactTripleSources
import NormalCheck
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 60000
set_option maxHeartbeats 0
open TriangleCertified TriangleLocal
namespace ExactTriple
theorem tags : ∀ x ∈ sourceTags, tagCheck board x :=
  all_check (by decide +kernel)
theorem validOut : ∀ j ∈ n.indices,checkOutput board n j=true :=
  all_check (by decide +kernel)
theorem validTwice : ∀ j ∈ n.doubleIndices,checkTwice n compressedFast (sourceTags.map Prod.snd) j=true :=
  all_check (by decide +kernel)

theorem freeCard : n.free.card=0 := by decide +kernel
theorem twoCard : n.two.card=3 := by decide +kernel
theorem index0 : ∀ j ∈ (List.range' 0 14),checkIndex n compressedFast (sourceTags.map Prod.snd) j=true :=
  all_check (by decide +kernel)
theorem index14 : ∀ j ∈ (List.range' 14 14),checkIndex n compressedFast (sourceTags.map Prod.snd) j=true :=
  all_check (by decide +kernel)
theorem index28 : ∀ j ∈ (List.range' 28 14),checkIndex n compressedFast (sourceTags.map Prod.snd) j=true :=
  all_check (by decide +kernel)
theorem index42 : ∀ j ∈ (List.range' 42 14),checkIndex n compressedFast (sourceTags.map Prod.snd) j=true :=
  all_check (by decide +kernel)
theorem index56 : ∀ j ∈ (List.range' 56 14),checkIndex n compressedFast (sourceTags.map Prod.snd) j=true :=
  all_check (by decide +kernel)
theorem index70 : ∀ j ∈ (List.range' 70 14),checkIndex n compressedFast (sourceTags.map Prod.snd) j=true :=
  all_check (by decide +kernel)
theorem index84 : ∀ j ∈ (List.range' 84 14),checkIndex n compressedFast (sourceTags.map Prod.snd) j=true :=
  all_check (by decide +kernel)
theorem index98 : ∀ j ∈ (List.range' 98 14),checkIndex n compressedFast (sourceTags.map Prod.snd) j=true :=
  all_check (by decide +kernel)
theorem index112 : ∀ j ∈ (List.range' 112 14),checkIndex n compressedFast (sourceTags.map Prod.snd) j=true :=
  all_check (by decide +kernel)
theorem index126 : ∀ j ∈ (List.range' 126 14),checkIndex n compressedFast (sourceTags.map Prod.snd) j=true :=
  all_check (by decide +kernel)
theorem index140 : ∀ j ∈ (List.range' 140 14),checkIndex n compressedFast (sourceTags.map Prod.snd) j=true :=
  all_check (by decide +kernel)
theorem index154 : ∀ j ∈ (List.range' 154 14),checkIndex n compressedFast (sourceTags.map Prod.snd) j=true :=
  all_check (by decide +kernel)
theorem validIndex (j : ℕ) (hj : j∈board.baseCoords) : checkIndex n compressedFast (sourceTags.map Prod.snd) j=true := by
  have h : j<168 := List.mem_range.mp hj
  by_cases h0 : j < 14
  · exact index0 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h14 : j < 28
  · exact index14 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h28 : j < 42
  · exact index28 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h42 : j < 56
  · exact index42 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h56 : j < 70
  · exact index56 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h70 : j < 84
  · exact index70 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h84 : j < 98
  · exact index84 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h98 : j < 112
  · exact index98 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h112 : j < 126
  · exact index112 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h126 : j < 140
  · exact index126 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h140 : j < 154
  · exact index140 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact index154 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
theorem boundary0 : ∀ j ∈ List.range' 0 7,
    (board.cells Board.local6 j).all (fun m => checkColumn n compressedFast m)=true :=
  all_check (by decide +kernel)
theorem boundary7 : ∀ j ∈ List.range' 7 7,
    (board.cells Board.local6 j).all (fun m => checkColumn n compressedFast m)=true :=
  all_check (by decide +kernel)
theorem boundary14 : ∀ j ∈ List.range' 14 7,
    (board.cells Board.local6 j).all (fun m => checkColumn n compressedFast m)=true :=
  all_check (by decide +kernel)
theorem boundary21 : ∀ j ∈ List.range' 21 7,
    (board.cells Board.local6 j).all (fun m => checkColumn n compressedFast m)=true :=
  all_check (by decide +kernel)
theorem boundary28 : ∀ j ∈ List.range' 28 7,
    (board.cells Board.local6 j).all (fun m => checkColumn n compressedFast m)=true :=
  all_check (by decide +kernel)
theorem boundary35 : ∀ j ∈ List.range' 35 7,
    (board.cells Board.local6 j).all (fun m => checkColumn n compressedFast m)=true :=
  all_check (by decide +kernel)
theorem validColumn (m : ℕ) (hm : m∈board.degree6) : checkColumn n compressedFast m=true := by
  obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp hm
  have h : j<42 := List.mem_range.mp hj
  by_cases h0 : j < 7
  · exact List.all_eq_true.mp (boundary0 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)) m hm
  by_cases h7 : j < 14
  · exact List.all_eq_true.mp (boundary7 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)) m hm
  by_cases h14 : j < 21
  · exact List.all_eq_true.mp (boundary14 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)) m hm
  by_cases h21 : j < 28
  · exact List.all_eq_true.mp (boundary21 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)) m hm
  by_cases h28 : j < 35
  · exact List.all_eq_true.mp (boundary28 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)) m hm
  exact List.all_eq_true.mp (boundary35 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)) m hm
end ExactTriple
