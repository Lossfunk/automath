import LocalSystems
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi

open scoped BigOperators
namespace ModularToeplitz

variable {F I G : Type*} [Field F] [Fintype I] [AddCommGroup G] [Module F G]
variable {V W : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
variable (A : ∀ i, V i →ₗ[F] W i) (B : ∀ i, G →ₗ[F] W i)

noncomputable def jointMap : ((∀ i, V i) × G) →ₗ[F] (∀ i, W i) :=
  LinearMap.pi (fun i =>
    (A i).comp ((LinearMap.proj i).comp (LinearMap.fst F _ _)) -
    (B i).comp (LinearMap.snd F _ _))

lemma jointMap_ker_iff (w : (∀ i, V i) × G) :
    w ∈ LinearMap.ker (jointMap A B) ↔ ∀ i, A i (w.1 i) = B i w.2 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h i
    apply sub_eq_zero.mp
    exact congrFun h i
  · intro h
    funext i
    exact sub_eq_zero.mpr (h i)

abbrev compatible := ⨅ i, (LinearMap.range (A i)).comap (B i)

noncomputable def jointParam : LinearMap.ker (jointMap A B) →ₗ[F] compatible A B where
  toFun w := ⟨w.val.2, (Submodule.mem_iInf _).mpr (fun i =>
    ⟨w.val.1 i,(jointMap_ker_iff A B w.val).mp w.property i⟩)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma jointParam_surjective : Function.Surjective (jointParam A B) := by
  intro g
  have H (i : I) : ∃ v : V i, A i v = B i g.val :=
    ((Submodule.mem_iInf _).mp g.property i)
  choose v hv using H
  exact ⟨⟨(v,g.val),(jointMap_ker_iff A B _).mpr hv⟩,rfl⟩

noncomputable def jointParam_ker : LinearMap.ker (jointParam A B) ≃ₗ[F]
    ((i : I) → LinearMap.ker (A i)) where
  toFun w i := ⟨w.val.val.1 i, LinearMap.mem_ker.mpr (by
    have h := (jointMap_ker_iff A B w.val.val).mp w.val.property i
    have hz : w.val.val.2 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp w.property)
    rw [h,hz,map_zero])⟩
  invFun u := ⟨⟨(fun i => (u i).val,0),(jointMap_ker_iff A B _).mpr (fun i => by
      rw [map_zero]; exact LinearMap.mem_ker.mp (u i).property)⟩,
    LinearMap.mem_ker.mpr rfl⟩
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (congrArg Subtype.val (LinearMap.mem_ker.mp w.property)).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem joint_nullity [FiniteDimensional F G] [∀ i, FiniteDimensional F (V i)] :
    Module.finrank F (LinearMap.ker (jointMap A B)) =
      (∑ i, Module.finrank F (LinearMap.ker (A i))) +
        Module.finrank F (compatible A B) := by
  classical
  have h := LinearMap.finrank_range_add_finrank_ker (jointParam A B)
  rw [LinearMap.range_eq_top.mpr (jointParam_surjective A B),finrank_top,
    (jointParam_ker A B).finrank_eq, Module.finrank_pi_fintype] at h
  omega

#print axioms joint_nullity
end ModularToeplitz
