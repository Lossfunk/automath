import CompressionCheck

noncomputable section
namespace TriangleCertified
open TriangleLocal
namespace Board
variable (b : Board) (f : Nat → Chain)
variable (hc : ∀ j ∈ b.positions, coreCheck b f j=true)

include hc in
theorem local_checks (j : ℕ) (hj : j∈b.positions) :
    (∀ q ∈ cells2, b.locate (TriangleCycle.extMask (b.block j) q)=(j,q) ∧
      let k := TriangleCycle.extMask (b.block j) q
      agrees (applyRaw b.complex.d (b.complex.surface k) ++
      applyRaw b.complex.tree (b.complex.d k) ++
      applyRaw b.complex.basisLift (b.complex.project k)) [(k,1)]) ∧
    (∀ q ∈ Board.local6, let k := TriangleCycle.extMask (b.block j) q
      agrees (NormalData.compressedColumn b.complex k) (f k)) ∧
    (∀ i ∈ List.range 4, let k := 4*j+i
      agrees (applyRaw b.complex.d (b.complex.basisLift k)) [] ∧
      agrees (applyRaw b.complex.project (b.complex.basisLift k)) [(k,1)]) := by
  have h := hc j hj
  unfold coreCheck at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  exact ⟨all_check h.1.1,all_check h.1.2,all_check h.2⟩

theorem mem_coord (k : ℕ) (hk : k ∈ b.baseCoords) :
    k/4 ∈ b.positions ∧ k%4 ∈ List.range 4 := by
  simp only [baseCoords,List.mem_range,positions] at hk ⊢
  omega

theorem basis_supports (k : ℕ) (hk : k∈b.baseCoords) :
    supported b.degree5 (b.liftBasis k) := by
  obtain ⟨h₁,h₂⟩ := b.mem_coord k hk
  apply b.supported_block _ _ h₁
  rintro ⟨i,a⟩ hi
  have h : k%4 ∈ [0,1,2,3] := by
    have hr := List.mem_range.mp h₂
    have he : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
    simpa using he
  exact TriangleLocal.basis_support _ h i a hi

include hc in
theorem equiv_compressed (k : ℕ) (hk : k∈b.degree6) :
    agrees (NormalData.compressedColumn b.complex k) (f k) := by
  obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hk
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  exact (b.local_checks f hc j hj).2.1 q hq

def checks_valid
    (ds : ∀ k ∈ b.degree6,supported b.degree5 (b.fastBd k))
    (dd : ∀ k ∈ b.degree6,lin (applyRaw b.fastBd (b.fastBd k))=0) :
    b.complex.Valid where
  dSupport := ds
  dd := dd
  projection := by
    intro k hk
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hk
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    change supported b.baseCoords (b.proj _)
    unfold Board.proj
    rw [(b.local_checks f hc j hj).1 q hq |>.1]
    intro x hx
    obtain ⟨⟨i,a⟩,hm,rfl⟩ := List.mem_map.mp hx
    have h₁ : j<b.masks.length := List.mem_range.mp hj
    have h₂ := TriangleLocal.project_support q hq i a hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h₂
    apply List.mem_range.mpr
    change 4*j+i < 4*b.masks.length
    omega
  inclusion := b.basis_supports
  includedCycles := by
    intro k hk
    have h := b.mem_coord k hk
    have hh := (b.local_checks f hc (k/4) h.1).2.2 (k%4) h.2 |>.1
    rwa [show 4*(k/4)+k%4=k by omega] at hh
  projectInclude := by
    intro k hk
    have h := b.mem_coord k hk
    have hh := ((b.local_checks f hc (k/4) h.1).2.2 (k%4) h.2).2
    rwa [show 4*(k/4)+k%4=k by omega] at hh
  filled := by
    intro k hk
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hk
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    change supported b.degree6 (b.liftSurface _)
    unfold Board.liftSurface
    rw [(b.local_checks f hc j hj).1 q hq |>.1]
    apply scale_supported
    apply b.supported_block _ _ hj
    rintro ⟨i,a⟩ hi
    exact List.mem_append_left _ (TriangleLocal.fill_supported q hq i a hi)
  reconstruct := by
    intro k hk
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hk
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact ((b.local_checks f hc j hj).1 q hq).2

end Board
end TriangleCertified
