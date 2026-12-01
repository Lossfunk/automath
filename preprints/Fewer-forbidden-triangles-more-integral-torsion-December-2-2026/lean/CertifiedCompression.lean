import CertifiedTransfer

noncomputable section
namespace TriangleCertified
open TriangleLocal

structure ComplexData where
  degree5 : List Nat
  degree6 : List Nat
  compressed : List Nat
  d : Nat → Chain
  project : Nat → Chain
  basisLift : Nat → Chain
  surface : Nat → Chain
  tree : Nat → Chain

namespace ComplexData

variable (a : ComplexData)

def cycle : AddSubgroup Vec := chains a.degree5 ⊓ (linMap a.d).ker

structure Valid : Prop where
  dSupport : ∀ k ∈ a.degree6, supported a.degree5 (a.d k)
  dd : ∀ k ∈ a.degree6, lin (applyRaw a.d (a.d k)) = 0
  projection : ∀ k ∈ a.degree5, supported a.compressed (a.project k)
  inclusion : ∀ k ∈ a.compressed, supported a.degree5 (a.basisLift k)
  includedCycles : ∀ k ∈ a.compressed, agrees (applyRaw a.d (a.basisLift k)) []
  projectInclude : ∀ k ∈ a.compressed, agrees (applyRaw a.project (a.basisLift k)) [(k,1)]
  filled : ∀ k ∈ a.degree5, supported a.degree6 (a.surface k)
  reconstruct : ∀ k ∈ a.degree5, agrees
    (applyRaw a.d (a.surface k) ++ applyRaw a.tree (a.d k) ++
      applyRaw a.basisLift (a.project k)) [(k,1)]

variable (v : a.Valid)

def bd : chains a.degree6 →+ a.cycle where
  toFun x := ⟨linMap a.d x,⟨supported_map _ v.dSupport x.2,
    by
      change ((linMap a.d).comp (linMap a.d)) x = 0
      apply column_ext _ 0 ?_ x.2
      intro k hk
      simp only [AddMonoidHom.comp_apply,lmap_single,one_zsmul,AddMonoidHom.zero_apply]
      rw [← lin_raw]
      exact v.dd k hk
    ⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

def p : a.cycle →+ chains a.compressed where
  toFun x := ⟨linMap a.project x,supported_map _ v.projection x.2.1⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

def incl : chains a.compressed →+ a.cycle where
  toFun x := ⟨linMap a.basisLift x,⟨supported_map _ v.inclusion x.2,by
    change ((linMap a.d).comp (linMap a.basisLift)) x = 0
    apply column_ext _ 0 ?_ x.2
    intro k hk
    simp only [AddMonoidHom.comp_apply,lmap_single,one_zsmul,AddMonoidHom.zero_apply]
    rw [← lin_raw]
    exact agrees_vec (v.includedCycles k hk)⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem pi (x : chains a.compressed) : a.p v (a.incl v x)=x := by
  apply Subtype.ext
  change ((linMap a.project).comp (linMap a.basisLift)) x = x.1
  apply column_ext _ (AddMonoidHom.id _) ?_ x.2
  intro k hk
  simp only [AddMonoidHom.comp_apply,lmap_single,one_zsmul,AddMonoidHom.id_apply]
  rw [← lin_raw]
  simpa [lin] using agrees_vec (v.projectInclude k hk)

theorem reassemble (x : a.cycle) : x-a.incl v (a.p v x) ∈ (a.bd v).range := by
  refine ⟨onChains _ v.filled ⟨x,x.2.1⟩,Subtype.ext ?_⟩
  change linMap a.d (linMap a.surface x) = (x : Vec) - linMap a.basisLift (linMap a.project x)
  have h := column_ext (s := a.degree5)
    ((linMap a.d).comp (linMap a.surface) + (linMap a.tree).comp (linMap a.d) +
      (linMap a.basisLift).comp (linMap a.project)) (AddMonoidHom.id Vec) ?_ x.2.1
  · change linMap a.d (linMap a.surface x) + linMap a.tree (linMap a.d x) +
        linMap a.basisLift (linMap a.project x) = (x:Vec) at h
    have hz : linMap a.d x=0 := x.2.2
    rw [hz,map_zero,add_zero] at h
    exact eq_sub_of_add_eq h
  · intro k hk
    simp only [AddMonoidHom.add_apply,AddMonoidHom.comp_apply,AddMonoidHom.id_apply,lmap_single,one_zsmul]
    simpa [lin_append,lin_raw,lin,add_assoc] using agrees_vec (v.reconstruct k hk)

abbrev homology := a.cycle ⧸ (a.bd v).range
abbrev compressedHomology := chains a.compressed ⧸ ((a.p v).comp (a.bd v)).range

def compress : a.homology v ≃+ a.compressedHomology v :=
  transfer (a.bd v) (a.p v) (a.incl v) (a.pi v) (a.reassemble v)

end ComplexData
end TriangleCertified

#print axioms TriangleCertified.ComplexData.compress
