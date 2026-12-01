import TripleAtlas
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
namespace TripleCycle
theorem parityColumn2 {t q : ℕ} (ht : t ∈ allMasks) (hq : q ∈ local6) :
    (parityEvalRaw 2 (relativeBoundary (TriangleCycle.extMask t q))) % 2 = 0 := by
  revert q
  have h : ∀ j : Fin 3, ∀ t ∈ groupMasks j.val,
      (local6.all (fun q =>
        decide ((parityEvalRaw 2 (relativeBoundary (TriangleCycle.extMask t q))) % 2 = 0))) = true := by
    intro j t ht
    fin_cases j <;>
      simp only [Fin.isValue,groupMasks,List.mem_cons,List.not_mem_nil,or_false] at ht <;>
      rcases ht with e|e|e|e|e|e|e|e|e|e|e|e|e|e <;>
      rw [e] <;> decide +kernel
  rcases mask_mem ht with ha | hb | hc
  · exact TriangleLocal.all_check (h 0 t ha)
  · exact TriangleLocal.all_check (h 1 t hb)
  · exact TriangleLocal.all_check (h 2 t hc)
end TripleCycle
#print axioms TripleCycle.parityColumn2
