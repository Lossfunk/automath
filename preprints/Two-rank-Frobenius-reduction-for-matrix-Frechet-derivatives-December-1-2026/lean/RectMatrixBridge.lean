import MatrixDerivative
import AlignedFullRank

namespace PrimeGeneral
open MvPolynomial Finset Matrix
open scoped BigOperators Matrix
noncomputable section
variable {F : Type*} [CommRing F]

noncomputable def reverseRectColumns (m n : ℕ) : (Fin m × Fin n → F) ≃ₗ[F] Matrix (Fin m) (Fin n) F where
  toFun f := Matrix.of fun i j => f (i,j.rev)
  invFun M := fun ij => M ij.1 ij.2.rev
  left_inv f := by funext ij; simp
  right_inv M := by ext i j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def matrixRectCoords (m n : ℕ) : Rect F m n ≃ₗ[F] Matrix (Fin m) (Fin n) F :=
  (rectEquiv m n).trans (reverseRectColumns m n)

lemma matrixRectCoords_mk (m n : ℕ) (f : P F) (i : Fin m) (j : Fin n) :
    matrixRectCoords (F:=F) m n (q m n f) i j = coeff (degAt i j.rev) f := rfl

lemma matrixRectCoords_mul_x (m n : ℕ) (z : Rect F m n) :
    matrixRectCoords (F:=F) m n (q m n Xp*z) = jordanShift (F:=F) m * matrixRectCoords (F:=F) m n z := by
  obtain ⟨f,hf⟩ := (Ideal.Quotient.mk_surjective z : ∃ f, q (F:=F) m n f = z)
  change q (F:=F) m n f = z at hf
  rw [←hf]
  ext i j
  rw [←map_mul,matrixRectCoords_mk,coeff_xshift,Matrix.mul_apply]
  simp only [jordanShift,Matrix.of_apply,matrixRectCoords_mk,ite_mul,one_mul,zero_mul]
  by_cases h : 0<(i:ℕ)
  · let k : Fin m := ⟨(i:ℕ)-1, by have := i.isLt; omega⟩
    have hiff (a : Fin m) : (i:ℕ)=(a:ℕ)+1 ↔ a=k := by
      rw [Fin.ext_iff]
      change _ ↔ (a:ℕ)=(i:ℕ)-1
      omega
    simp_rw [hiff]
    simp [h,k]
  · have hnot (a : Fin m) : (i:ℕ)≠(a:ℕ)+1 := by omega
    simp [h,hnot]

lemma matrixRectCoords_mul_y (m n : ℕ) (z : Rect F m n) :
    matrixRectCoords (F:=F) m n (q m n Yp*z) = matrixRectCoords (F:=F) m n z * jordanShift (F:=F) n := by
  obtain ⟨f,hf⟩ := (Ideal.Quotient.mk_surjective z : ∃ f, q (F:=F) m n f = z)
  change q (F:=F) m n f = z at hf
  rw [←hf]
  ext i j
  rw [←map_mul,matrixRectCoords_mk,coeff_yshift,Matrix.mul_apply]
  simp only [jordanShift,Matrix.of_apply,matrixRectCoords_mk,mul_ite,mul_one,mul_zero]
  by_cases h : 0<(j.rev:ℕ)
  · have hjrev := Fin.val_rev j
    let k : Fin n := ⟨(j:ℕ)+1, by have := j.isLt; omega⟩
    have hiff (a : Fin n) : (a:ℕ)=(j:ℕ)+1 ↔ a=k := by
      rw [Fin.ext_iff]
    simp_rw [hiff]
    have hk : (k.rev:ℕ)=(j.rev:ℕ)-1 := by
      rw [Fin.val_rev,Fin.val_rev]
      dsimp [k]
      omega
    rw [if_pos h]
    simp only [Finset.sum_ite_eq',mem_univ,if_true,hk]
  · have hjrev := Fin.val_rev j
    have hnot (a : Fin n) : (a:ℕ)≠(j:ℕ)+1 := by have := a.isLt; have := j.isLt; omega
    rw [if_neg h]
    simp [hnot]


abbrev RectMat (F : Type*) (m n : ℕ) := Matrix (Fin m) (Fin n) F

def matrixLeft (m n : ℕ) : Module.End F (RectMat F m n) where
  toFun E := jordanShift m * E
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' c E := (Matrix.mul_smul _ c E).trans rfl

def matrixRight (m n : ℕ) : Module.End F (RectMat F m n) where
  toFun E := E * jordanShift n
  map_add' _ _ := Matrix.add_mul _ _ _
  map_smul' c E := (Matrix.smul_mul c E _).trans rfl

theorem matrixRect_conj_x (m n : ℕ) :
    (matrixRectCoords (F:=F) m n).conjRingEquiv (Algebra.lmul F (Rect F m n) (q m n Xp)) =
      matrixLeft m n := by
  apply LinearMap.ext
  intro z
  simpa using matrixRectCoords_mul_x m n ((matrixRectCoords (F:=F) m n).symm z)

theorem matrixRect_conj_y (m n : ℕ) :
    (matrixRectCoords (F:=F) m n).conjRingEquiv (Algebra.lmul F (Rect F m n) (q m n Yp)) =
      matrixRight m n := by
  apply LinearMap.ext
  intro z
  simpa using matrixRectCoords_mul_y m n ((matrixRectCoords (F:=F) m n).symm z)

def rectDerivMon (m n d : ℕ) : Module.End F (RectMat F m n) :=
  ∑ i ∈ range (d+1), matrixLeft m n ^ i * matrixRight m n ^ (d-i)

def rectDeriv (m n e : ℕ) (f : Polynomial F) : Module.End F (RectMat F m n) :=
  ∑ j ∈ f.support, if j=0 then 0 else f.coeff j • rectDerivMon m n (j*e-1)

lemma geom_lmul (m n d : ℕ) :
    Algebra.lmul F (Rect F m n) (q m n (geom d)) = derivativeMonomial m n d := by
  simp [geom,derivativeMonomial,mon,map_sum,map_mul,map_pow]

lemma matrixRect_conj_mon (m n d : ℕ) :
    (matrixRectCoords (F:=F) m n).conjRingEquiv (derivativeMonomial m n d) =
      rectDerivMon m n d := by
  simp only [derivativeMonomial,rectDerivMon,map_sum,map_mul,map_pow,matrixRect_conj_x,matrixRect_conj_y]

theorem matrixRect_conj_deriv (m n e : ℕ) (f : Polynomial F) :
    (matrixRectCoords (F:=F) m n).conjRingEquiv (Algebra.lmul F (Rect F m n) (q m n (dividedScaled e f))) =
      rectDeriv m n e f := by
  simp only [dividedScaled,rectDeriv,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : j=0
  · simp [h]
  · simp only [h,if_false,map_mul,geom_lmul]
    rw [matrixRect_conj_mon]
    apply LinearMap.ext
    intro E
    change (matrixRectCoords (F:=F) m n) ((q m n (C (f.coeff j))) * (matrixRectCoords (F:=F) m n).symm (rectDerivMon m n (j*e-1) E)) = _
    have com (c : F) : q m n (C c) = algebraMap F (Rect F m n) c := by
      rfl
    rw [com,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,map_smul,LinearEquiv.apply_symm_apply]
    rfl

#print axioms matrixRect_conj_deriv
end
end PrimeGeneral
