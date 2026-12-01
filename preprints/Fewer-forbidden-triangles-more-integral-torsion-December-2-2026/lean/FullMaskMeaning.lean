import FullSemanticGrades

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

namespace FullCycle
open BitFaces TriangleCycle

theorem arc_encoding_left : ∀ i : Fin 42,
    globalSrc i.val < 7 ∧ globalDst i.val < 7 ∧ globalSrc i.val ≠ globalDst i.val ∧
    arcIndex (globalSrc i.val) (globalDst i.val) = i.val := by decide +kernel

theorem arc_encoding_right : ∀ x y : Fin 7, x≠y →
    arcIndex x.val y.val < 42 ∧ globalSrc (arcIndex x.val y.val)=x.val ∧
      globalDst (arcIndex x.val y.val)=y.val := by decide +kernel

theorem retained_exact (s : ℕ) : remainsForbidden s=true ↔
    ∃ t ∈ allMasks, decode 42 t ⊆ decode 42 s := by
  simp only [remainsForbidden,List.any_eq_true,beq_iff_eq]
  exact ⟨fun ⟨t,ht,h⟩ => ⟨t,ht,(BitFaces.submask_iff (check_masks t ht).2.2.1).mp h⟩,
    fun ⟨t,ht,h⟩ => ⟨t,ht,(BitFaces.submask_iff (check_masks t ht).2.2.1).mpr h⟩⟩

theorem listed_erase (s i : ℕ) (hi : i ∈ globalArcs s) :
    decode 42 (s ^^^ (1 <<< i)) = (decode 42 s).erase i := by
  apply BitFaces.erase
  rw [← BitFaces.listed]
  exact List.mem_toFinset.mpr hi

theorem listed_erase_bounded (s i : ℕ) (hs : s < 2^42) (hi : i ∈ globalArcs s) :
    s ^^^ (1 <<< i) < 2^42 := by
  apply Nat.xor_lt_two_pow hs
  have hi' := List.mem_range.mp (List.mem_filter.mp hi).1
  rw [Nat.shiftLeft_eq,Nat.one_mul]
  exact Nat.pow_lt_pow_right (by decide) hi'

theorem simplex_index_order (s : ℕ) : (globalArcs s).Pairwise (· < ·) :=
  (List.pairwise_lt_range).filter _

/-- The decoded column sign uses the index in the increasing arc list. The mask
is the actual face with that edge removed, retained only if it contains a forbidden triangle. -/
theorem boundary_meaning (s : ℕ) (c : Chain) :
    c = relativeBoundary s ↔ c = ((globalArcs s).zipIdx).filterMap fun (i,j) =>
      let d := s ^^^ (1 <<< i)
      if remainsForbidden d then some (d,if j%2 = 0 then 1 else -1) else none := by
  rfl

end FullCycle
#print axioms FullCycle.arc_encoding_left
#print axioms FullCycle.retained_exact
#print axioms FullCycle.listed_erase
#print axioms FullCycle.simplex_index_order
