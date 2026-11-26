import Residues
import Mathlib.LinearAlgebra.Matrix.ToLin

open Polynomial Finset
open scoped BigOperators Polynomial Matrix
namespace ToeplitzResidues
variable {F : Type*} [Field F]

noncomputable def gamma (H : F[X]) (j : ℤ) : F :=
  if 0 ≤ j then H.coeff j.toNat else 0

noncomputable def toeplitz {R C : ℕ} (H : F[X]) (c : ℕ) : Matrix (Fin R) (Fin C) F :=
  fun i j => gamma H ((j.val:ℤ)-(i.val:ℤ)+(c:ℤ))

noncomputable def reversedInput {C : ℕ} (u : Fin C → F) : F[X] :=
  ∑ j, monomial (C-1-j.val) (u j)

lemma coefficient_reversedInput {C : ℕ} (u : Fin C → F) (t : ℕ) (ht : t<C) :
    (reversedInput u).coeff t = u ⟨C-1-t,by omega⟩ := by
  let j : Fin C := ⟨C-1-t,by omega⟩
  have he : C-1-j.val=t := by dsimp [j]; omega
  rw [reversedInput,finset_sum_coeff,Finset.sum_eq_single j]
  · rw [coeff_monomial,if_pos (by omega)]
  · intro b _ hn
    have hne : t ≠ C-1-b.val := by
      intro hh
      apply hn
      apply Fin.ext
      dsimp [j]
      have := b.isLt
      omega
    simp [coeff_monomial,hne,Ne.symm hne]
  · simp

lemma coefficient_reversedInput_high {C : ℕ} (u : Fin C → F) (t : ℕ) (ht : C≤t) :
    (reversedInput u).coeff t = 0 := by
  rw [reversedInput,finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  have hj := j.isLt
  have hne : t ≠ C-1-j.val := by omega
  simp [coeff_monomial,hne,Ne.symm hne]

lemma gamma_coefficient {R C : ℕ} (H : F[X]) (c : ℕ) (hR : R ≤ c+C)
    (i : Fin R) (j : Fin C) (a : F) :
    (H * monomial (C-1-j.val) a).coeff (c+C-1-i.val) =
      gamma H ((j.val:ℤ)-(i.val:ℤ)+(c:ℤ)) * a := by
  let p := C-1-j.val
  let t := c+C-1-i.val
  have hi := i.isLt
  have hj := j.isLt
  rw [← C_mul_X_pow_eq_monomial]
  rw [show H * (Polynomial.C a * X^p) = (H * X^p)*Polynomial.C a by ring,coeff_mul_C,coeff_mul_X_pow']
  unfold gamma
  have hmatch : p≤t ↔ (0:ℤ) ≤ (j.val:ℤ)-(i.val:ℤ)+(c:ℤ) := by
    dsimp [p,t]
    omega
  have hid : t-p = (((j.val:ℤ)-(i.val:ℤ)+(c:ℤ))).toNat := by
    dsimp [p,t]
    omega
  change (if p≤t then H.coeff (t-p) else 0)*a = _
  simp only [hmatch,hid]

/-- The actual orientation of Noferini's Toeplitz block: reversing the input
coordinates turns its row equations into a consecutive coefficient window. -/
theorem toeplitz_row_coeff {R C : ℕ} (H : F[X]) (c : ℕ) (hR : R ≤ c+C)
    (u : Fin C → F) (i : Fin R) :
    (toeplitz H c *ᵥ u) i = (H*reversedInput u).coeff (c+C-1-i.val) := by
  rw [reversedInput,mul_sum,finset_sum_coeff,Matrix.mulVec,dotProduct]
  exact Finset.sum_congr rfl (fun j _ => (gamma_coefficient H c hR i j (u j)).symm)

theorem toeplitz_ker_iff_window {R C : ℕ} (H : F[X]) (c : ℕ) (hR : R ≤ c+C)
    (u : Fin C → F) :
    (toeplitz (R:=R) H c *ᵥ u)=0 ↔
      ∀ t, c+C-R ≤ t → t < c+C → (H*reversedInput u).coeff t=0 := by
  constructor
  · intro h t h₁ h₂
    let i : Fin R := ⟨c+C-1-t,by omega⟩
    have e : c+C-1-i.val=t := by dsimp [i]; omega
    rw [← e,← toeplitz_row_coeff H c hR u i,h]
    rfl
  · intro h
    funext i
    have hi := i.isLt
    rw [toeplitz_row_coeff H c hR]
    exact h _ (by omega) (by omega)

#print axioms toeplitz_ker_iff_window
end ToeplitzResidues
