import RectMatrixBridge

namespace PrimeGeneral
open MvPolynomial Finset Matrix
open scoped BigOperators Matrix
noncomputable section

variable {F : Type*} [CommRing F]

lemma rectLeft_pow_apply (m n k : ℕ) (E : RectMat F m n) :
    (matrixLeft m n ^ k : Module.End F (RectMat F m n)) E = (jordanShift m)^k * E := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,ih,pow_succ',Matrix.mul_assoc]
    rfl

lemma rectRight_pow_apply (m n k : ℕ) (E : RectMat F m n) :
    (matrixRight m n ^ k : Module.End F (RectMat F m n)) E = E * (jordanShift n)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,ih,pow_succ,←Matrix.mul_assoc]
    rfl

/-- The formal Fréchet derivative on the m by n perturbation block of
two nilpotent Jordan blocks, for the polynomial z ↦ f(z^e), e > 0. -/
theorem rectDeriv_apply (m n e : ℕ) (he : 0 < e) (f : Polynomial F) (E : RectMat F m n) :
    rectDeriv m n e f E =
     ∑ j ∈ f.support, f.coeff j • ∑ i ∈ range (j*e),
       (jordanShift m)^i * E * (jordanShift n)^(j*e-1-i) := by
  rw [rectDeriv,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hz : j = 0
  · simp [hz]
  · have h : j*e-1+1 = j*e := by have := Nat.mul_pos (Nat.pos_of_ne_zero hz) he; omega
    simp only [hz,if_false,LinearMap.smul_apply,rectDerivMon,LinearMap.sum_apply,h]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Module.End.mul_apply,rectLeft_pow_apply,rectRight_pow_apply,Matrix.mul_assoc]

variable {K U W : Type*} [Field K] [AddCommGroup U] [AddCommGroup W]
  [Module K U] [Module K W]

theorem end_conj_imageRank (eq : U ≃ₗ[K] W) (L : Module.End K U) :
    imageRank (eq.conjRingEquiv L) = imageRank L := by
  have r : LinearMap.range (eq.conjRingEquiv L) =
      Submodule.map eq.toLinearMap (LinearMap.range L) := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨L (eq.symm z),⟨eq.symm z,rfl⟩,rfl⟩
    · rintro ⟨u,⟨x,rfl⟩,rfl⟩
      exact ⟨eq x,by change eq (L (eq.symm (eq x))) = eq (L x); simp⟩
  unfold imageRank
  rw [r,eq.finrank_map_eq]

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem aligned_matrix_derivative_rank (a M N ℓ : ℕ) (f : Polynomial K) :
    let P₀ := p^a
    let r := ((P₀-1)*ℓ)%P₀
    let Q := ((P₀-1)*ℓ)/P₀
    let b := q (F:=K) M N ((Xp-Yp)^Q * (dividedScaled 1 f)^ℓ)
    imageRank (rectDeriv (P₀*M) (P₀*N) P₀ f ^ ℓ) =
      P₀*((P₀-r)*imageRank (LinearMap.mulLeft K b)+
        r*imageRank (LinearMap.mulLeft K (coarseDiff (F:=K) M N * b))) := by
  dsimp only
  rw [←matrixRect_conj_deriv,←map_pow,end_conj_imageRank,←map_pow]
  exact aligned_divided_power_rank p a M N ℓ f

#print axioms rectDeriv_apply
#print axioms aligned_matrix_derivative_rank
end
end PrimeGeneral
