import Echelon
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped BigOperators
open Polynomial Matrix
namespace CommProbe
variable {F I : Type*} [Field F] [Fintype I]

/-- Column b is S^b times the initial moment-curve vector. -/
def trajectory (c : I → ℕ) (s : I → F) (m : ℕ) (t : F) : Matrix I (Fin m) F :=
  Matrix.of fun j b => s j ^ b.val * t ^ c j

noncomputable def blockPoly {a : ℕ} (E : Matrix (Fin a) I F)
    (c : I → ℕ) (s : I → F) (shift : Fin a → ℕ) : Matrix (Fin a) (Fin a) F[X] :=
  Matrix.of fun i b => ∑ j, Polynomial.monomial (c j - shift i) (E i j * s j ^ b.val)

theorem block_eval {a : ℕ} (E : Matrix (Fin a) I F) (c : I → ℕ) (s : I → F) (t : F) :
    (Polynomial.evalRingHom t).mapMatrix (blockPoly E c s (fun _ => 0)) =
      E * trajectory c s a t := by
  ext i b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom,
    blockPoly, Matrix.of_apply, Nat.sub_zero, Polynomial.eval_finset_sum,
    Polynomial.eval_monomial, Matrix.mul_apply, trajectory]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem block_nondegeneracy {a : ℕ} (E : Matrix (Fin a) I F) (c : I → ℕ)
    (hc : Function.Injective c) (s : I → F) (hs : Function.Injective s)
    (p : Fin a → I) (hp : Function.Injective p)
    (hpiv : ∀ i, E i (p i) ≠ 0) (hz : ∀ i j, c j < c (p i) → E i j = 0) :
    (blockPoly E c s (fun _ => 0)).det ≠ 0 := by
  classical
  let G := blockPoly E c s (fun i => c (p i))
  let H := blockPoly E c s (fun _ => 0)
  have hG : (Polynomial.evalRingHom (0 : F)).mapMatrix G =
      diagonal (fun i => E i (p i)) * vandermonde (s ∘ p) := by
    ext1 i b
    simp only [G, blockPoly, RingHom.mapMatrix_apply, Matrix.map_apply,
      Polynomial.coe_evalRingHom, Matrix.of_apply, Polynomial.eval_finset_sum,
      Polynomial.eval_monomial, Matrix.diagonal_mul, vandermonde_apply, Function.comp_apply]
    rw [Finset.sum_eq_single (p i)]
    · simp
    · intro j _ hj
      rcases lt_or_gt_of_ne (fun he => hj (hc he)) with hl | hg
      · simp [hz i j hl]
      · rw [zero_pow (Nat.sub_ne_zero_of_lt hg), mul_zero]
    · simp
  have hGdet : G.det ≠ 0 := by
    intro hg
    have hout := (Polynomial.evalRingHom (0 : F)).map_det G
    rw [hG, Matrix.det_mul, Matrix.det_diagonal, hg, map_zero] at hout
    exact (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hpiv i))
      (Matrix.det_vandermonde_ne_zero_iff.mpr (hs.comp hp))) hout.symm
  have hH : H = diagonal (fun i => (Polynomial.X : F[X]) ^ c (p i)) * G := by
    ext1 i b
    simp only [H, G, blockPoly, Matrix.of_apply, Matrix.diagonal_mul, Nat.sub_zero,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : c j < c (p i)
    · simp [hz i j h]
    · rw [Polynomial.X_pow_mul_monomial, Nat.sub_add_cancel (Nat.le_of_not_gt h)]
  change H.det ≠ 0
  rw [hH, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr
    (fun i _ => pow_ne_zero _ Polynomial.X_ne_zero)) hGdet

theorem block_degree {a : ℕ} (E : Matrix (Fin a) I F) (s : I → F)
    (c : I → ℕ) (d : ℕ) (hd : ∀ i, c i ≤ d) :
    (blockPoly E c s (fun _ => 0)).det.natDegree ≤ a * d := by
  classical
  rw [Matrix.det_apply']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro p _
  refine Polynomial.natDegree_mul_le.trans ?_
  have hsign : ((↑(↑(Equiv.Perm.sign p) : ℤ) : F[X])).natDegree = 0 := by simp
  rw [hsign, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin a, d := by
      apply Finset.sum_le_sum
      intro i _
      simp only [blockPoly, Matrix.of_apply, Nat.sub_zero]
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro j _
      exact (Polynomial.natDegree_monomial_le _).trans (hd j)
    _ = _ := by simp

theorem block_bad_seeds {a : ℕ} (E : Matrix (Fin a) I F) (c : I → ℕ)
    (hc : Function.Injective c) (s : I → F) (hs : Function.Injective s)
    (p : Fin a → I) (hp : Function.Injective p)
    (hpiv : ∀ i, E i (p i) ≠ 0) (hz : ∀ i j, c j < c (p i) → E i j = 0)
    (d : ℕ) (hd : ∀ i, c i ≤ d) (T : Finset F) : by classical exact
    (T.filter (fun t => (E * trajectory c s a t).det = 0)).card ≤ a * d := by
  classical
  let P := (blockPoly E c s (fun _ => 0)).det
  have hp0 : P ≠ 0 := block_nondegeneracy E c hc s hs p hp hpiv hz
  refine (Polynomial.card_le_degree_of_subset_roots (p := P) ?_).trans
    (block_degree E s c d hd)
  intro t ht
  have he : (E * trajectory c s a t).det = 0 :=
    (Finset.mem_filter.mp (Finset.mem_def.mpr ht)).2
  apply (Polynomial.mem_roots hp0).mpr
  have hmap := (Polynomial.evalRingHom t).map_det (blockPoly E c s (fun _ => 0))
  rw [block_eval E c s t, he] at hmap
  exact hmap

end CommProbe
