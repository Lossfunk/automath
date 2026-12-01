import TiltedCoefficients

namespace PrimeGeneral
open MvPolynomial Finset
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

theorem coarseMap_algebraMap (P M N : ℕ) (a : K) :
    coarseMap P M N (algebraMap K (Rect K M N) a) =
      algebraMap K (Rect K (P*M) (P*N)) a := by
  change coarseMap P M N (q M N (C a)) = q (P*M) (P*N) (C a)
  rw [coarseMap_q,scaleVars_C]

def tiltLinear (P M N i j : ℕ) : Rect K M N →ₗ[K] Rect K (P*M) (P*N) where
  toFun := tiltTerm P M N i j
  map_add' x y := by simp [tiltTerm,mul_add]
  map_smul' r x := by
    simp only [tiltTerm,Algebra.smul_def,RingHom.id_apply,map_mul,coarseMap_algebraMap]
    ring

def tiltAssemble (P M N : ℕ) : ((Fin P × Fin P) → Rect K M N) →ₗ[K] Rect K (P*M) (P*N) :=
  ∑ ij : Fin P × Fin P, (tiltLinear P M N ij.1.val ij.2.val).comp (LinearMap.proj ij)

theorem tiltAssemble_single (P M N : ℕ) (ij : Fin P × Fin P) (a : Rect K M N) :
    tiltAssemble (K:=K) P M N (Pi.single ij a) = tiltTerm P M N ij.1.val ij.2.val a := by
  classical
  simp only [tiltAssemble,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
  rw [Finset.sum_eq_single ij]
  · simp [tiltLinear]
  · intro k _ ne
    rw [Pi.single_eq_of_ne ne,map_zero]
  · simp

def rectIndex (P M N : ℕ) (hp : 0 < P) :
    (Fin (P*M) × Fin (P*N)) ≃ (Fin P × Fin P) × (Fin M × Fin N) :=
  (((divModIndex P M hp).prodCongr (divModIndex P N hp)).trans
    (Equiv.prodProdProdComm _ _ _ _)).trans (Equiv.prodComm _ _)

theorem rectIndex_forward (P M N : ℕ) (hp : 0 < P) (i : Fin (P*M) × Fin (P*N)) :
    (rectIndex P M N hp i).1.1.val = i.1.val%P ∧
    (rectIndex P M N hp i).1.2.val = i.2.val%P ∧
    (rectIndex P M N hp i).2.1.val = i.1.val/P ∧
    (rectIndex P M N hp i).2.2.val = i.2.val/P :=
  ⟨rfl,rfl,rfl,rfl⟩

def prodCurry (ι η : Type*) : (ι × η → K) ≃ₗ[K] (ι → η → K) where
  toFun x i j := x (i,j)
  invFun x ij := x ij.1 ij.2
  left_inv x := rfl
  right_inv x := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rawToCoarse (P M N : ℕ) (hp : 0 < P) :
    (Fin (P*M) × Fin (P*N) → K) ≃ₗ[K] ((Fin P × Fin P) → Rect K M N) :=
  ((LinearEquiv.funCongrLeft K K (rectIndex P M N hp).symm).trans (prodCurry _ _)).trans
    (LinearEquiv.piCongrRight fun _ => (rectEquiv M N).symm)

theorem rectEquiv_qmon (m n : ℕ) (ij : Fin m × Fin n) :
    rectEquiv (F:=K) m n (q m n (mon ij.1.val ij.2.val)) = Pi.single ij 1 := by
  classical
  funext uv
  change qCoords (F:=K) m n (q (F:=K) m n (mon ij.1.val ij.2.val)) uv = _
  rw [qCoords_mk,coeff_mon,Pi.single_apply]
  have eq : (ij.1.val=uv.1.val ∧ ij.2.val=uv.2.val) ↔ ij=uv := by
    constructor
    · exact fun ⟨a,b⟩ => Prod.ext (Fin.ext a) (Fin.ext b)
    · rintro rfl
      exact ⟨rfl,rfl⟩
  simp [eq,eq_comm]

theorem rawToCoarse_single (P M N : ℕ) (hp : 0 < P)
    (i : Fin (P*M) × Fin (P*N)) :
    rawToCoarse (K:=K) P M N hp (Pi.single i 1) =
      Pi.single (rectIndex P M N hp i).1
        (q M N (mon (rectIndex P M N hp i).2.1.val (rectIndex P M N hp i).2.2.val)) := by
  classical
  funext k
  apply (rectEquiv (F:=K) M N).injective
  funext l
  by_cases a : k = (rectIndex P M N hp i).1
  · rw [a,Pi.single_eq_same,rectEquiv_qmon]
    change ((rectEquiv (F:=K) M N) ((rectEquiv (F:=K) M N).symm
      (fun j => (Pi.single i 1 : _ → K) ((rectIndex P M N hp).symm ((rectIndex P M N hp i).1,j))))) l = _
    rw [LinearEquiv.apply_symm_apply,Pi.single_apply,Pi.single_apply]
    have e : (rectIndex P M N hp).symm ((rectIndex P M N hp i).1,l) = i ↔ l = (rectIndex P M N hp i).2 := by
      rw [Equiv.symm_apply_eq]
      exact ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext rfl h⟩
    simp [e]
  · rw [Pi.single_eq_of_ne a,map_zero]
    change ((rectEquiv (F:=K) M N) ((rectEquiv (F:=K) M N).symm
      (fun j => (Pi.single i 1 : _ → K) ((rectIndex P M N hp).symm (k,j))))) l = 0
    rw [LinearEquiv.apply_symm_apply,Pi.single_apply]
    have ne : (rectIndex P M N hp).symm (k,l) ≠ i := by
      rw [ne_eq,Equiv.symm_apply_eq]
      exact fun e => a (congrArg Prod.fst e)
    simp [ne]

#print axioms rawToCoarse_single
end
end PrimeGeneral
