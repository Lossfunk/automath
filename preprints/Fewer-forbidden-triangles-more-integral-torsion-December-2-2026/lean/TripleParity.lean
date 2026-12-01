import TripleParity0
import TripleParity1
import TripleParity2
namespace TripleCycle
theorem all_parityColumns (s : ℕ) (hs : s ∈ faces6) (i : Fin 3) :
    (parityEvalRaw i (relativeBoundary s)) % 2 = 0 := by
  obtain ⟨t,ht,he⟩ := List.mem_flatMap.mp hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
  fin_cases i
  · exact parityColumn0 ht hq
  · exact parityColumn1 ht hq
  · exact parityColumn2 ht hq
end TripleCycle
