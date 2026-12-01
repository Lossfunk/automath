import ExactTripleSetup
import TriangleHomologyWitness

open TriangleCertified TriangleLocal
namespace ExactTriple

theorem toStandardMasks : ∀ t∈masks,t∈TripleCycle.allMasks :=
  all_check (by decide +kernel)
theorem fromStandardMasks : ∀ t∈TripleCycle.allMasks,t∈masks :=
  all_check (by decide +kernel)

theorem maskBounded : ∀ t ∈ board.masks,t<2^42 :=
  fun t h => (TripleCycle.check_masks t (toStandardMasks t h)).2.2.1

theorem relative_column (s : ℕ) : a.d s = TripleCycle.relativeBoundary s := by
  change board.fastBd s = _
  rw [board.fast_boundary maskBounded]
  unfold TripleCycle.relativeBoundary
  apply List.filterMap_congr
  intro p hp
  obtain ⟨i,j⟩ := p
  have he (d : ℕ) : Board.fastKeep d board.masks = TripleCycle.remainsForbidden d := by
    apply Bool.eq_iff_iff.mpr
    simp only [Board.fastKeep,TripleCycle.remainsForbidden,List.any_eq_true]
    exact ⟨fun ⟨t,ht,h⟩=>⟨t,toStandardMasks t ht,h⟩,
      fun ⟨t,ht,h⟩=>⟨t,fromStandardMasks t ht,h⟩⟩
  simp only [he]

theorem sem5 (s : ℕ) : s ∈ a.degree5 ↔ TripleCycle.semanticFace 2 s := by
  change s∈board.atlas cells2 ↔ _
  rw [board.mem_atlas,TripleCycle.degree5_actual s |>.symm]
  simp only [TripleCycle.faces5,List.mem_flatMap]
  exact ⟨fun ⟨t,ht,h⟩ => ⟨t,toStandardMasks t ht,h⟩,
    fun ⟨t,ht,h⟩ => ⟨t,fromStandardMasks t ht,h⟩⟩

theorem sem6 (s : ℕ) : s ∈ a.degree6 ↔ TripleCycle.semanticFace 3 s := by
  change s∈board.atlas Board.local6 ↔ _
  rw [board.mem_atlas,TripleCycle.degree6_actual s |>.symm]
  simp only [TripleCycle.faces6,List.mem_flatMap]
  exact ⟨fun ⟨t,ht,h⟩ => ⟨t,toStandardMasks t ht,h⟩,
    fun ⟨t,ht,h⟩ => ⟨t,fromStandardMasks t ht,h⟩⟩

theorem dSupport (s : ℕ) (hs : s∈a.degree6) :
    supported a.degree5 (a.d s) := by
  rw [relative_column]
  intro q hq
  exact (sem5 _).mpr (TripleCycle.boundary_valid s ((sem6 s).mp hs) q hq)

theorem dSquare (s : ℕ) (hs : s∈a.degree6) :
    lin (applyRaw a.d (a.d s))=0 := by
  have hb := (TripleCycle.law_boundary_squared s ((sem6 s).mp hs).1)
  have hf : a.d = TripleCycle.relativeBoundary := funext relative_column
  simpa [hf,lin_raw,lin,lmap_single] using hb

end ExactTriple
