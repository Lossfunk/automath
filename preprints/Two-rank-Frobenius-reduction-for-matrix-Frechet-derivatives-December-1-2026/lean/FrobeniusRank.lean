import RectangularResidues
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing

namespace PrimeGeneral
open scoped BigOperators
noncomputable section
variable {K W I : Type*} [Field K] [AddCommGroup W] [Module K W]

abbrev imageRank (f : W →ₗ[K] W) : ℕ := Module.finrank K (LinearMap.range f)

def componentMap (f : I → W →ₗ[K] W) : (I → W) →ₗ[K] (I → W) :=
  LinearMap.pi (fun i => (f i).comp (LinearMap.proj i))

theorem componentMap_apply (f : I → W →ₗ[K] W) (x : I → W) (i : I) :
    componentMap f x i = f i (x i) := rfl

def componentRange (f : I → W →ₗ[K] W) :
    LinearMap.range (componentMap f) ≃ₗ[K] ((i : I) → LinearMap.range (f i)) := by
  classical
  let g : LinearMap.range (componentMap f) →ₗ[K] ((i : I) → LinearMap.range (f i)) :=
    { toFun := fun y i => ⟨y.val i, by
        obtain ⟨x,ex⟩ := LinearMap.mem_range.mp y.prop
        exact ⟨x i,congrFun ex i⟩⟩
      map_add' := fun a b => by ext i; rfl
      map_smul' := fun a b => by ext i; rfl }
  apply LinearEquiv.ofBijective g
  constructor
  · intro a b h
    apply Subtype.ext
    funext i
    exact congrArg (fun x : ((i : I) → LinearMap.range (f i)) => (x i).val) h
  · intro y
    have all (i : I) := LinearMap.mem_range.mp (y i).prop
    choose x ex using all
    refine ⟨⟨fun i => (y i).val,⟨x,funext ex⟩⟩,?_⟩
    ext i
    rfl

theorem component_rank [Fintype I] [Module.Finite K W] (f : I → W →ₗ[K] W) :
    imageRank (componentMap f) = ∑ i, imageRank (f i) := by
  unfold imageRank
  rw [(componentRange f).finrank_eq,Module.finrank_pi_fintype]

theorem carry_count (P r : ℕ) (hr : r ≤ P) :
    (Finset.univ.filter (fun i : Fin P => P ≤ i.val+r)).card = r := by
  have c : (Finset.univ : Finset (Fin r)).card = r := by simp
  conv_rhs => rw [←c]
  symm
  apply Finset.card_bij (fun i _ => (⟨P-r+i.val,by have := i.isLt; omega⟩ : Fin P))
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      change P ≤ (P-r+i.val)+r
      omega⟩
  · intro i hi j hj e
    have h := congrArg Fin.val e
    change P-r+i.val = P-r+j.val at h
    exact Fin.ext (by omega)
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    let j : Fin r := ⟨i.val-(P-r),by have := i.isLt; omega⟩
    refine ⟨j,Finset.mem_univ _,Fin.ext ?_⟩
    change P-r+(i.val-(P-r)) = i.val
    omega

theorem two_rank_sum [Module.Finite K W] (P r : ℕ) (hr : r ≤ P)
    (basic lifted : W →ₗ[K] W) :
    imageRank (componentMap (fun i : Fin P × Fin P =>
      if P ≤ i.1.val+r then lifted else basic)) =
      P*((P-r)*imageRank basic+r*imageRank lifted) := by
  rw [component_rank,Finset.univ_product_univ.symm,Finset.sum_product]
  have inner (i : Fin P) :
      (∑ j : Fin P, imageRank (if P ≤ i.val+r then lifted else basic)) =
        P*(if P ≤ i.val+r then imageRank lifted else imageRank basic) := by
    by_cases h : P ≤ i.val+r <;> simp [h,Nat.nsmul_eq_mul]
  change (∑ i : Fin P, ∑ j : Fin P,
    imageRank (if P ≤ i.val+r then lifted else basic)) = _
  simp_rw [inner]
  rw [←Finset.mul_sum,Finset.sum_ite]
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,carry_count P r hr]
  have n := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ : Finset (Fin P))) (fun i => P ≤ i.val+r)
  rw [carry_count P r hr, Finset.card_univ, Fintype.card_fin] at n
  have eq : ((Finset.univ : Finset (Fin P)).filter
      (fun i : Fin P => ¬ P ≤ i.val+r)).card = P-r := by omega
  rw [eq,add_comm]

#print axioms component_rank
#print axioms two_rank_sum
end
end PrimeGeneral
