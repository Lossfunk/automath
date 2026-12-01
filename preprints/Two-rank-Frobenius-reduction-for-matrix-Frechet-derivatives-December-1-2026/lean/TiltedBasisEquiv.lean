import TiltedBasis

namespace PrimeGeneral
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

def tiltColumns (P M N : ℕ) (hp : 0 < P) :
    (Fin (P*M) × Fin (P*N)) → (Fin (P*M) × Fin (P*N)) → K :=
  fun i => qCoords (F:=K) (P*M) (P*N)
    (tiltAssemble (K:=K) P M N (rawToCoarse (K:=K) P M N hp (Pi.single i 1)))

theorem tiltColumns_formula (P M N : ℕ) (hp : 0 < P)
    (i j : Fin (P*M) × Fin (P*N)) (hle : i.1.val ≤ j.1.val) :
    tiltColumns (K:=K) P M N hp i j =
      if i.1.val=j.1.val ∧ i.2.val=j.2.val then 1 else 0 := by
  unfold tiltColumns
  rw [rawToCoarse_single,tiltAssemble_single]
  obtain ⟨a,b,c,d⟩ := rectIndex_forward P M N hp i
  rw [tiltTerm_coeff_leading _ _ _ _ _ _ _ _ (by rw [a,c,Nat.div_add_mod]; exact hle)]
  rw [a,b,c,d,Nat.div_add_mod,Nat.div_add_mod]

theorem tiltColumns_diag (P M N : ℕ) (hp : 0 < P)
    (i : Fin (P*M) × Fin (P*N)) :
    tiltColumns (K:=K) P M N hp i i = 1 := by
  rw [tiltColumns_formula _ _ _ hp _ _ le_rfl]
  simp

theorem tiltColumns_zero (P M N : ℕ) (hp : 0 < P)
    (i j : Fin (P*M) × Fin (P*N)) (ne : i ≠ j) (hle : i.1.val ≤ j.1.val) :
    tiltColumns (K:=K) P M N hp i j = 0 := by
  rw [tiltColumns_formula _ _ _ hp _ _ hle,if_neg (fun ⟨a,b⟩ => ne (Prod.ext (Fin.ext a) (Fin.ext b)))]

def tiltRawEquiv (P M N : ℕ) (hp : 0 < P) :
    (Fin (P*M) × Fin (P*N) → K) ≃ₗ[K] (Fin (P*M) × Fin (P*N) → K) :=
  triangularEquiv (fun i => i.1.val) (tiltColumns P M N hp)
    (tiltColumns_diag P M N hp) (tiltColumns_zero P M N hp)

theorem tiltRaw_square (P M N : ℕ) (hp : 0 < P) :
    (qCoords (F:=K) (P*M) (P*N)).comp
      ((tiltAssemble (K:=K) P M N).comp (rawToCoarse (K:=K) P M N hp).toLinearMap) =
      (tiltRawEquiv (K:=K) P M N hp).toLinearMap := by
  classical
  apply (Pi.basisFun K (Fin (P*M) × Fin (P*N))).ext
  intro i
  rw [Pi.basisFun_apply]
  funext j
  change tiltColumns P M N hp i j =
    columnsMap (tiltColumns (K:=K) P M N hp) (Pi.single i 1) j
  rw [columnsMap_apply,Finset.sum_eq_single i]
  · simp
  · intro k _ h
    rw [Pi.single_eq_of_ne h,zero_mul]
  · simp

/-- Actual tilted residue basis of the large rectangular quotient, not
merely an isomorphism of abstract spaces of the same dimension. -/
def tiltBasisEquiv (P M N : ℕ) (hp : 0 < P) :
    ((Fin P × Fin P) → Rect K M N) ≃ₗ[K] Rect K (P*M) (P*N) :=
  (rawToCoarse P M N hp).symm.trans
    ((tiltRawEquiv P M N hp).trans (rectEquiv (P*M) (P*N)).symm)

theorem tiltBasisEquiv_apply (P M N : ℕ) (hp : 0 < P)
    (x : (Fin P × Fin P) → Rect K M N) :
    tiltBasisEquiv (K:=K) P M N hp x = tiltAssemble (K:=K) P M N x := by
  apply (rectEquiv (F:=K) (P*M) (P*N)).injective
  have h := congrArg (fun f : (Fin (P*M) × Fin (P*N) → K) →ₗ[K] _ =>
    f ((rawToCoarse P M N hp).symm x)) (tiltRaw_square (K:=K) P M N hp)
  change rectEquiv (F:=K) (P*M) (P*N)
    (tiltAssemble (K:=K) P M N (rawToCoarse P M N hp ((rawToCoarse P M N hp).symm x))) =
    tiltRawEquiv (K:=K) P M N hp ((rawToCoarse P M N hp).symm x) at h
  rw [LinearEquiv.apply_symm_apply] at h
  change rectEquiv (F:=K) (P*M) (P*N)
    ((rectEquiv (F:=K) (P*M) (P*N)).symm
      (tiltRawEquiv (K:=K) P M N hp ((rawToCoarse P M N hp).symm x))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact h.symm

#print axioms tiltBasisEquiv_apply
end
end PrimeGeneral
