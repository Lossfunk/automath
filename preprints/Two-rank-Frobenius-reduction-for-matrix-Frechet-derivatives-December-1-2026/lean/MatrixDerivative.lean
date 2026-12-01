import MatrixModel

namespace PrimeGeneral
open Finset Matrix
open scoped BigOperators Matrix
variable {F : Type*} [CommRing F]

abbrev Square (F : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) F

noncomputable def matrixDerivativeMonomial (n d : ℕ) : Module.End F (Square F n) :=
  ∑ i ∈ range (d+1),
    (LinearMap.mulLeft F (jordanShift (F:=F) n))^i *
    (LinearMap.mulRight F (jordanShift (F:=F) n))^(d-i)

lemma matrix_conj_x (n : ℕ) :
    (matrixCoords (F:=F) n).conjRingEquiv (Algebra.lmul F (Rect F n n) (q n n Xp))
      = LinearMap.mulLeft F (jordanShift (F:=F) n) := by
  apply LinearMap.ext
  intro z
  have h := matrixCoords_mul_x n ((matrixCoords (F:=F) n).symm z)
  simpa using h

lemma matrix_conj_y (n : ℕ) :
    (matrixCoords (F:=F) n).conjRingEquiv (Algebra.lmul F (Rect F n n) (q n n Yp))
      = LinearMap.mulRight F (jordanShift (F:=F) n) := by
  apply LinearMap.ext
  intro z
  have h := matrixCoords_mul_y n ((matrixCoords (F:=F) n).symm z)
  simpa using h

theorem matrix_conj_derivative (n d : ℕ) :
    (matrixCoords (F:=F) n).conjRingEquiv (derivativeMonomial n n d)
      = matrixDerivativeMonomial (F:=F) n d := by
  simp only [derivativeMonomial,matrixDerivativeMonomial,map_sum,map_mul,map_pow,
    matrix_conj_x,matrix_conj_y]

lemma left_end_pow_apply (n : ℕ) (J E : Square F n) (k : ℕ) :
    ((LinearMap.mulLeft F J : Module.End F (Square F n))^k) E = J^k*E := by
  induction k generalizing E with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,LinearMap.mulLeft_apply,ih,pow_succ',mul_assoc]

lemma right_end_pow_apply (n : ℕ) (J E : Square F n) (k : ℕ) :
    ((LinearMap.mulRight F J : Module.End F (Square F n))^k) E = E*J^k := by
  induction k generalizing E with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,LinearMap.mulRight_apply,ih,pow_succ,mul_assoc]

theorem matrixDerivative_apply (n d : ℕ) (E : Square F n) :
    matrixDerivativeMonomial n d E =
      ∑ i ∈ range (d+1), (jordanShift (F:=F) n)^i * E * (jordanShift (F:=F) n)^(d-i) := by
  unfold matrixDerivativeMonomial
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Module.End.mul_apply,left_end_pow_apply,right_end_pow_apply,mul_assoc]

variable [IsDomain F] (p : ℕ) [Fact p.Prime] [CharP F p]

theorem matrix_frechet_exact_indices :
    let L := matrixDerivativeMonomial (F:=F) (Side p) (p^2-1)
    let M := L + matrixDerivativeMonomial (F:=F) (Side p) (p^2+p-1)
    L^p≠0 ∧ L^(p+1)=0 ∧ M^(p+1)≠0 ∧ M^(p+2)=0 := by
  have h := formal_derivative_distinct_indices (F:=F) p
  dsimp only at h ⊢
  let e := (matrixCoords (F:=F) (Side p)).conjRingEquiv
  have eq0 (f : Module.End F (Rect F (Side p) (Side p))) : e f=0 ↔ f=0 := by
    rw [←e.map_zero]; exact e.injective.eq_iff
  have eqk (f : Module.End F (Rect F (Side p) (Side p))) (k : ℕ) : (e f)^k=0 ↔ f^k=0 := by
    rw [←map_pow,eq0]
  have ex d : e (derivativeMonomial (Side p) (Side p) d)=
      matrixDerivativeMonomial (F:=F) (Side p) d := matrix_conj_derivative _ _
  rw [←ex,←ex,←map_add]
  exact ⟨fun hn => h.1 ((eqk _ _).mp hn), (eqk _ _).mpr h.2.1,
    fun hn => h.2.2.1 ((eqk _ _).mp hn), (eqk _ _).mpr h.2.2.2⟩

#print axioms matrixDerivative_apply
#print axioms matrix_conj_derivative
#print axioms matrix_frechet_exact_indices
end PrimeGeneral
