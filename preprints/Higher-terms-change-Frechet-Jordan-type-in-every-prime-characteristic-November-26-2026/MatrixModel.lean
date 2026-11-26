import CoordinateModel
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fin.Rev

namespace PrimeGeneral
open MvPolynomial Finset Matrix
open scoped BigOperators Matrix

variable {F : Type*} [CommRing F]

noncomputable def reverseColumns (n : ℕ) : (Fin n × Fin n → F) ≃ₗ[F] Matrix (Fin n) (Fin n) F where
  toFun f := Matrix.of fun i j => f (i,j.rev)
  invFun M := fun ij => M ij.1 ij.2.rev
  left_inv f := by funext ij; simp
  right_inv M := by ext i j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def matrixCoords (n : ℕ) : Rect F n n ≃ₗ[F] Matrix (Fin n) (Fin n) F :=
  (rectEquiv n n).trans (reverseColumns n)

lemma matrixCoords_mk (n : ℕ) (f : P F) (i j : Fin n) :
    matrixCoords (F:=F) n (q n n f) i j = coeff (degAt i j.rev) f := rfl

def jordanShift (n : ℕ) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if (i:ℕ)=(j:ℕ)+1 then 1 else 0

lemma coeff_xshift (f : P F) (i j : ℕ) :
    coeff (degAt i j) (Xp*f) = if (0 < i) then coeff (degAt (i-1) j) f else 0 := by
  rw [show (Xp : P F)=mon 1 0 by simp [mon],coeff_mul_mon]
  have h : (1 ≤ i) ↔ (0 < i) := by omega
  simp [h]

lemma coeff_yshift (f : P F) (i j : ℕ) :
    coeff (degAt i j) (Yp*f) = if (0 < j) then coeff (degAt i (j-1)) f else 0 := by
  rw [show (Yp : P F)=mon 0 1 by simp [mon],coeff_mul_mon]
  have h : (1 ≤ j) ↔ (0 < j) := by omega
  simp [h]

lemma matrixCoords_mul_x (n : ℕ) (z : Rect F n n) :
    matrixCoords (F:=F) n (q n n Xp*z) = jordanShift (F:=F) n * matrixCoords (F:=F) n z := by
  obtain ⟨f,hf⟩ := (Ideal.Quotient.mk_surjective z : ∃ f, q (F:=F) n n f = z)
  change q (F:=F) n n f = z at hf
  rw [←hf]
  ext i j
  rw [←map_mul,matrixCoords_mk,coeff_xshift,Matrix.mul_apply]
  simp only [jordanShift,Matrix.of_apply,matrixCoords_mk,ite_mul,one_mul,zero_mul]
  by_cases h : 0<(i:ℕ)
  · let k : Fin n := ⟨(i:ℕ)-1, by have := i.isLt; omega⟩
    have hiff (a : Fin n) : (i:ℕ)=(a:ℕ)+1 ↔ a=k := by
      rw [Fin.ext_iff]
      change _ ↔ (a:ℕ)=(i:ℕ)-1
      omega
    simp_rw [hiff]
    simp [h,k]
  · have hnot (a : Fin n) : (i:ℕ)≠(a:ℕ)+1 := by omega
    simp [h,hnot]

lemma matrixCoords_mul_y (n : ℕ) (z : Rect F n n) :
    matrixCoords (F:=F) n (q n n Yp*z) = matrixCoords (F:=F) n z * jordanShift (F:=F) n := by
  obtain ⟨f,hf⟩ := (Ideal.Quotient.mk_surjective z : ∃ f, q (F:=F) n n f = z)
  change q (F:=F) n n f = z at hf
  rw [←hf]
  ext i j
  rw [←map_mul,matrixCoords_mk,coeff_yshift,Matrix.mul_apply]
  simp only [jordanShift,Matrix.of_apply,matrixCoords_mk,mul_ite,mul_one,mul_zero]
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

#print axioms matrixCoords_mul_x
#print axioms matrixCoords_mul_y
end PrimeGeneral
