import SmallRank
import Mathlib.Algebra.Polynomial.Taylor

open Polynomial Finset
open scoped BigOperators Polynomial Matrix
namespace ToeplitzResidues
variable {F : Type*} [Field F] [CharZero F]

lemma eval_det_nonzero_of_degrees {n : ℕ} (v : Fin n → F) (hv : Function.Injective v)
    (P : Fin n → F[X]) (hdeg : ∀ i, (P i).natDegree = i.val)
    (hnz : ∀ i, P i ≠ 0) :
    (Matrix.of (fun i j => ((P j).eval (v i)))).det ≠ 0 := by
  rw [Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials v P
      (fun i => (hdeg i).le),Matrix.det_mul]
  apply mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hv)
  rw [Matrix.det_of_upperTriangular
    (Matrix.matrixOfPolynomials_blockTriangular P (fun i => (hdeg i).le))]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  change (P i).coeff i.val ≠ 0
  rw [← hdeg i, coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (hnz i)

lemma translate_rank {n : ℕ} (p : F[X]) (hp : p ≠ 0) (hdeg : p.natDegree=n)
    (v : Fin (n+1) → F) (hv : Function.Injective v) :
    (Matrix.of (fun (i j : Fin (n+1)) => (taylor (v i) p).coeff j.val)).rank = n+1 := by
  let P (j : Fin (n+1)) := hasseDeriv (n-j.val) p
  have hd (j : Fin (n+1)) : (P j).natDegree = j.val := by
    dsimp [P]
    rw [natDegree_hasseDeriv,hdeg]
    have := j.isLt
    omega
  have hn (j : Fin (n+1)) : P j ≠ 0 := by
    have hs : (j.val+(n-j.val))=n := by have := j.isLt; omega
    have hh : (P j).coeff j.val ≠ 0 := by
      dsimp [P]
      have hlead : p.coeff n = p.leadingCoeff := hdeg ▸ coeff_natDegree
      rw [hasseDeriv_coeff,hs,hlead]
      apply mul_ne_zero _ (leadingCoeff_ne_zero.mpr hp)
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    exact fun e => hh (by simp [e])
  let B : Matrix (Fin (n+1)) (Fin (n+1)) F :=
    Matrix.of (fun i j => ((P j).eval (v i)))
  have hb : B.rank=n+1 := by
    have hu : IsUnit B := (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (eval_det_nonzero_of_degrees v hv P hd hn))
    simpa using Matrix.rank_of_isUnit B hu
  let A : Matrix (Fin (n+1)) (Fin (n+1)) F :=
    Matrix.of (fun i j => (taylor (v i) p).coeff j.val)
  have hBA : A.submatrix (Equiv.refl _) Fin.revPerm = B := by
    ext i j
    have hj : (Fin.revPerm j).val=n-j.val := by simp [Fin.revPerm,Fin.rev]
    simpa only [A,B,Matrix.submatrix_apply,Matrix.of_apply,Equiv.refl_apply,hj,taylor_coeff,P]
  rwa [← hBA,Matrix.rank_submatrix] at hb

/-- Translates at n+1 distinct locations of any degree-n nonzero
polynomial generate every polynomial of degree at most n. -/
theorem translates_span_degree {n : ℕ} (p : F[X]) (hp : p ≠ 0) (hd : p.natDegree=n)
    (v : Fin (n+1) → F) (hv : Function.Injective v) :
    Submodule.span F (Set.range (fun i => taylor (v i) p)) = degreeLT F (n+1) := by
  let e := degreeLTEquiv F (n+1)
  letI : FiniteDimensional F (degreeLT F (n+1)) :=
    FiniteDimensional.of_injective e.toLinearMap e.injective
  have gmem (i : Fin (n+1)) : taylor (v i) p∈degreeLT F (n+1) := by
    apply mem_degreeLT.mpr
    exact (degree_le_natDegree).trans_lt (by rw [natDegree_taylor,hd]; exact_mod_cast Nat.lt_succ_self n)
  let g (i : Fin (n+1)) : degreeLT F (n+1) := ⟨_,gmem i⟩
  let S := Submodule.span F (Set.range g)
  let A : Matrix (Fin (n+1)) (Fin (n+1)) F := Matrix.of
    (fun i j => (taylor (v i) p).coeff j.val)
  have hmap : Submodule.map e.toLinearMap S = Submodule.span F (Set.range A.row) := by
    unfold S
    rw [Submodule.map_span,← Set.range_comp]
    rfl
  have hr : Module.finrank F S=n+1 := by
    rw [←e.finrank_map_eq S,hmap,←Matrix.rank_eq_finrank_span_row]
    exact translate_rank p hp hd v hv
  have hdS : Module.finrank F (degreeLT F (n+1))=n+1 :=
    e.finrank_eq.trans (by rw [Module.finrank_pi,Fintype.card_fin])
  have htop : S=⊤ := Submodule.eq_top_of_finrank_eq (hr.trans hdS.symm)
  have hS : Submodule.map (degreeLT F (n+1)).subtype S =
      Submodule.span F (Set.range (fun i => taylor (v i) p)) := by
    unfold S
    rw [Submodule.map_span,←Set.range_comp]
    rfl
  rw [← hS,htop,Submodule.map_subtype_top]

#print axioms translates_span_degree
end ToeplitzResidues
