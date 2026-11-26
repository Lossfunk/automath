import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi

open scoped BigOperators
namespace ToeplitzResidues

variable {F I : Type*} [Field F] [Fintype I]
variable {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
variable {W : Type*} [AddCommGroup W] [Module F W]
variable (f : (i : I) → V i →ₗ[F] W) (r : I)

noncomputable def equalMap : ((i : I) → V i) →ₗ[F] (I → W) :=
  LinearMap.pi (fun i => (f i).comp (LinearMap.proj i) - (f r).comp (LinearMap.proj r))

abbrev commonImage := ⨅ i, LinearMap.range (f i)

omit [Fintype I] in
lemma equalMap_ker_iff (v : (i : I) → V i) :
    v ∈ LinearMap.ker (equalMap f r) ↔ ∀ i, f i (v i) = f r (v r) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h i
    have hi := congrFun h i
    exact sub_eq_zero.mp hi
  · intro h
    funext i
    exact sub_eq_zero.mpr (h i)

noncomputable def commonValue : LinearMap.ker (equalMap f r) →ₗ[F] commonImage f where
  toFun v := ⟨f r (v.val r), (Submodule.mem_iInf _).mpr (fun i =>
    ⟨v.val i,(equalMap_ker_iff f r v.val).mp v.property i⟩)⟩
  map_add' a b := by apply Subtype.ext; exact map_add (f r) _ _
  map_smul' a b := by apply Subtype.ext; exact map_smul (f r) _ _

theorem commonValue_surjective : Function.Surjective (commonValue f r) := by
  intro y
  have hh : ∀ i, ∃ v : V i, f i v = y.val := (Submodule.mem_iInf _).mp y.property
  choose v hv using hh
  refine ⟨⟨v,(equalMap_ker_iff f r _).mpr (fun i => (hv i).trans (hv r).symm)⟩,?_⟩
  apply Subtype.ext
  exact hv r

noncomputable def zeroValuesEquiv :
    LinearMap.ker (commonValue f r) ≃ₗ[F] ((i : I) → LinearMap.ker (f i)) where
  toFun x i :=
    ⟨x.val.val i, LinearMap.mem_ker.mpr
      (((equalMap_ker_iff f r _).mp x.val.property i).trans (congrArg Subtype.val
        (LinearMap.mem_ker.mp x.property)))⟩
  invFun y :=
    ⟨⟨fun i => (y i).val,(equalMap_ker_iff f r _).mpr (fun i =>
      (LinearMap.mem_ker.mp (y i).property).trans
        (LinearMap.mem_ker.mp (y r).property).symm)⟩,
      LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp (y r).property))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The dimension of the equal-moment space is the sum of the internal
residue-kernel dimensions and the dimension of the common image. -/
theorem equal_map_nullity [∀ i, FiniteDimensional F (V i)] :
    Module.finrank F (LinearMap.ker (equalMap f r)) =
      (∑ i, Module.finrank F (LinearMap.ker (f i))) +
        Module.finrank F (commonImage f) := by
  classical
  have hr := LinearMap.finrank_range_add_finrank_ker (commonValue f r)
  rw [LinearMap.range_eq_top.mpr (commonValue_surjective f r),finrank_top,
    (zeroValuesEquiv f r).finrank_eq, Module.finrank_pi_fintype] at hr
  omega

#print axioms equal_map_nullity
end ToeplitzResidues
