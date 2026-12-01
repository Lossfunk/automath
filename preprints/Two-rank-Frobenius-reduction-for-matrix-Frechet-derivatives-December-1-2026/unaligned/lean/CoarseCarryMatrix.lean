import GradeBlockDimensions
import CoarseCoefficientLookup

namespace PrimeGeneral
open MvPolynomial
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 700000
variable {K : Type*} [Field K]

def fineCarryScalar (P r a b : ℕ) (B : PrimeGeneral.P K) : K :=
  if a%P ≤ r ∧ b%P=r-a%P then
    (((-1 : K)^(r-a%P))*(r.choose (a%P) : K)) * coeff (degAt (a/P) (b/P)) B else 0

def coarseCarryEntry (P r : ℕ) {m n : ℕ} (B : PrimeGeneral.P K)
    (j i : BoxIndex m n) : K :=
  if i.1.val ≤ j.1.val ∧ i.2.val ≤ j.2.val then
    fineCarryScalar P r (j.1.val-i.1.val) (j.2.val-i.2.val) B else 0

def coarseCarryBlock (P r m n : ℕ) (hr : r<P) (B : PrimeGeneral.P K) (g : Fin P) :
    ({i : BoxIndex m n // boxGrade P (by omega) i=g} → K) →ₗ[K]
      ({j : BoxIndex m n // boxGrade P (by omega) j=addGrade P r hr g} → K) :=
  explicitMatrixAction fun j i => coarseCarryEntry P r B j.val i.val

theorem coefficient_entry_carry (P r : ℕ) {m n : ℕ} (hr : r<P) (B : PrimeGeneral.P K)
    (j i : BoxIndex m n) :
    rectCoefficientEntry ((Xp-Yp)^r * scaleVars P B) j i = coarseCarryEntry P r B j i := by
  unfold rectCoefficientEntry coarseCarryEntry
  split
  · exact fine_carry_lookup P r _ _ hr B
  · rfl

theorem residue_block_carry (P r m n : ℕ) (hr : r<P) (B : PrimeGeneral.P K) (g : Fin P) :
    residueRankBlock P r m n hr ((Xp-Yp)^r * scaleVars P B) g = coarseCarryBlock P r m n hr B g := by
  unfold residueRankBlock coarseCarryBlock
  congr 1
  funext j i
  exact coefficient_entry_carry P r hr B j.val i.val

theorem coarse_carry_rank (P r m n : ℕ) (hr : r<P) (B : PrimeGeneral.P K) :
    imageRank (LinearMap.mulLeft K (q (F:=K) m n ((Xp-Yp)^r * scaleVars P B))) =
      ∑ g : Fin P, mapRank (coarseCarryBlock P r m n hr B g) := by
  have h : HasResidue P r ((Xp-Yp)^r * scaleVars P B) := by
    simpa only [one_mul,add_zero] using
      residue_mul _ _ _ (residue_pow _ _ (residue_difference (K:=K) P) r) (residue_scale_zero P B)
  rw [arbitrary_graded_product_rank _ _ _ _ hr _ h]
  simp_rw [residue_block_carry]

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem arbitrary_matrix_derivative_coarse_entries (a m n ell : ℕ) (F : Polynomial K) :
    let P := p^a
    let r := ((P-1)*ell)%P
    let Q := ((P-1)*ell)/P
    let hr : r < P := Nat.mod_lt _ (pow_pos (Fact.out : p.Prime).pos _)
    let B := (Xp-Yp)^Q * (dividedScaled 1 F)^ell
    imageRank (rectDeriv m n P F ^ ell) =
      ∑ g : Fin P, mapRank (coarseCarryBlock P r m n hr B g) := by
  dsimp only
  rw [←matrixRect_conj_deriv,←map_pow,end_conj_imageRank,←map_pow]
  change imageRank (LinearMap.mulLeft K (q (F:=K) m n ((dividedScaled (p^a) F)^ell))) = _
  rw [dividedScaled_carry_factor p]
  exact coarse_carry_rank _ _ _ _ _ _

#print axioms arbitrary_matrix_derivative_coarse_entries
end
end PrimeGeneral
