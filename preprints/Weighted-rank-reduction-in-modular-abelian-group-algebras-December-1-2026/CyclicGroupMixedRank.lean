import CyclicGroupRootBasis

namespace PrimeGeneral
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1950000
set_option linter.unusedSectionVars false

variable (K : Type*) [Field K]

/-- Let the coarse abelian group have cyclic orders Q, and the fine group
cyclic orders Q×P. For P a positive characteristic power, mixed augmentation
generators admit an exact weighted rank reduction to the coarse group algebra. -/
theorem cyclic_group_mixed_rank (p a d : ℕ) [Fact p.Prime] [CharP K p]
    (hp : 1<p^a) (Q : TowerIndex d→ℕ) [∀ i, NeZero (Q i)]
    (M N : Matrix (TowerIndex d) (TowerIndex d) K) (mn : M*N=1) (nm : N*M=1)
    (m : TowerIndex d→ℕ) (b : CoarseGroupAlg K Q) :
    let P := p^a
    let cp := combineCoords (CoarseGroupAlg K Q) (frobeniusCoeffs p a M) (cyclicCoarseRoot K Q)
    imageRank (LinearMap.mulLeft K (coarseGroupAlgMap K P Q b *
      ∏ j : TowerIndex d, (combineCoords (FineGroupAlg K P Q) M (cyclicFineRoot K P Q) j)^(m j))) =
      ∑ e : TowerIndex d → Bool, (∏ j : TowerIndex d, carryMultiplicity P (powerResidue P (by omega) (m j)) (e j)) *
        imageRank (LinearMap.mulLeft K (b * ∏ j : TowerIndex d, (cp j)^(m j/P + if e j then 1 else 0))) := by
  let P := p^a
  letI := coarseGroupAlgebra K P Q
  letI := coarseGroupAlgebra_tower K P Q
  letI : Module.Finite K (CoarseGroupAlg K Q) := by
    change Module.Finite K (CoarseLabels Q →₀ K)
    infer_instance
  let S := cyclicProductRootSystem K p a d hp Q
  have roots : S.root = cyclicFineRoot K P Q := funext (cyclicProductRootSystem_root K p a d hp Q)
  have eq := mixed_tower_multiplication_rank p a d hp M N mn nm S m b
  dsimp only at eq
  rw [roots] at eq
  exact eq

theorem cyclic_group_mixed_power_rank (p a d : ℕ) [Fact p.Prime] [CharP K p]
    (hp : 1<p^a) (Q : TowerIndex d→ℕ) [∀ i, NeZero (Q i)]
    (M N : Matrix (TowerIndex d) (TowerIndex d) K) (mn : M*N=1) (nm : N*M=1)
    (m : TowerIndex d→ℕ) (b : CoarseGroupAlg K Q) (t : ℕ) :
    let P := p^a
    let cp := combineCoords (CoarseGroupAlg K Q) (frobeniusCoeffs p a M) (cyclicCoarseRoot K Q)
    imageRank (LinearMap.mulLeft K ((coarseGroupAlgMap K P Q b *
      ∏ j : TowerIndex d, (combineCoords (FineGroupAlg K P Q) M (cyclicFineRoot K P Q) j)^(m j))^t)) =
      ∑ e : TowerIndex d → Bool,
        (∏ j : TowerIndex d, carryMultiplicity P (powerResidue P (by omega) (m j*t)) (e j)) *
        imageRank (LinearMap.mulLeft K (b^t *
          ∏ j : TowerIndex d, (cp j)^((m j*t)/P + if e j then 1 else 0))) := by
  dsimp only
  rw [mul_pow,←map_pow,←Finset.prod_pow]
  simp_rw [←pow_mul]
  exact cyclic_group_mixed_rank K p a d hp Q M N mn nm (fun j => m j*t) (b^t)

#print axioms cyclic_group_mixed_power_rank
#print axioms cyclic_group_mixed_rank
end
end PrimeGeneral
