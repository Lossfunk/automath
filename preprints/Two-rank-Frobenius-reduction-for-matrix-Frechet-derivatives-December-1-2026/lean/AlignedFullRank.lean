import TiltedBasisEquiv

namespace PrimeGeneral
open MvPolynomial
noncomputable section
set_option maxHeartbeats 650000
variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem tilted_product_rank (a M N r : ℕ) (hr : r < p^a) (B : Rect K M N) :
    imageRank (LinearMap.mulLeft K
      (q (p^a*M) (p^a*N) (Xp-Yp)^r * coarseMap (p^a) M N B)) =
    p^a*((p^a-r)*imageRank (LinearMap.mulLeft K B)+
      r*imageRank (LinearMap.mulLeft K (coarseDiff (F:=K) M N * B))) := by
  classical
  let P₀ := p^a
  let W := Rect K M N
  let U := Rect K (P₀*M) (P₀*N)
  let J := Fin P₀ × Fin P₀
  let hP : 0 < P₀ := by omega
  let E := tiltBasisEquiv (K:=K) P₀ M N hP
  let L : U →ₗ[K] U :=
    LinearMap.mulLeft K (q (P₀*M) (P₀*N) (Xp-Yp)^r * coarseMap P₀ M N B)
  let base : W →ₗ[K] W := LinearMap.mulLeft K B
  let carry : W →ₗ[K] W := LinearMap.mulLeft K (coarseDiff (F:=K) M N * B)
  let shift := rotateResidues P₀ r hr
  let back : (J → W) ≃ₗ[K] (J → W) :=
    LinearEquiv.funCongrLeft K W shift.symm
  let piece : J → W →ₗ[K] W := fun i => if P₀ ≤ i.1.val+r then carry else base
  have single (i : J) (u : W) :
      back (componentMap piece (Pi.single i u)) = Pi.single (shift i) (piece i u) := by
    funext j
    change piece (shift.symm j) ((Pi.single i u : J → W) (shift.symm j)) =
      (Pi.single (shift i) (piece i u) : J → W) j
    by_cases e : j = shift i
    · subst j
      rw [Equiv.symm_apply_apply,Pi.single_eq_same,Pi.single_eq_same]
    · have e' : shift.symm j ≠ i := fun ex => e (shift.symm_apply_eq.mp ex)
      rw [Pi.single_eq_of_ne e',Pi.single_eq_of_ne e,map_zero]
  have maps : L.comp E.toLinearMap =
      E.toLinearMap.comp (back.toLinearMap.comp (componentMap piece)) := by
    apply LinearMap.pi_ext
    intro i u
    change L (E (Pi.single i u)) = E (back (componentMap piece (Pi.single i u)))
    rw [single,tiltBasisEquiv_apply,tiltBasisEquiv_apply,tiltAssemble_single,tiltAssemble_single]
    have C := tilt_carry (F:=K) p a M N r hr i.1 i.2 B u
    change (q (P₀*M) (P₀*N) (Xp-Yp)^r * coarseMap P₀ M N B) *
      tiltTerm P₀ M N i.1.val i.2.val u =
      tiltTerm P₀ M N (shift i).1.val (shift i).2.val (piece i u)
    rw [rotateResidues_fst,rotateResidues_snd,C]
    by_cases e : P₀ ≤ i.1.val+r
    · simp only [P₀] at e ⊢
      simp [piece,P₀,e,carry,mul_assoc]
    · simp only [P₀] at e ⊢
      simp [piece,P₀,e,base]
  letI : Module.Finite K W := Module.Finite.of_surjective
    (rectEquiv (F:=K) M N).symm.toLinearMap (rectEquiv (F:=K) M N).symm.surjective
  change imageRank L = P₀*((P₀-r)*imageRank base+r*imageRank carry)
  apply cyclic_two_ranks P₀ r hr E.symm L base carry
  intro x i
  have h := congrArg (fun f : (J → W) →ₗ[K] U => f (E.symm x)) maps
  change L (E (E.symm x)) = E (back (componentMap piece (E.symm x))) at h
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h,LinearEquiv.symm_apply_apply]
  change piece (shift.symm (shift i)) (E.symm x (shift.symm (shift i))) = _
  rw [Equiv.symm_apply_apply]

/-- Exact rank of the full divided-difference power on a rectangular
prime-power-aligned quotient, for any coefficient polynomial over K. -/
theorem aligned_divided_power_rank (a M N ℓ : ℕ) (f : Polynomial K) :
    let P₀ := p^a
    let r := ((P₀-1)*ℓ)%P₀
    let Q := ((P₀-1)*ℓ)/P₀
    let b := q (F:=K) M N ((Xp-Yp)^Q * (dividedScaled 1 f)^ℓ)
    imageRank (LinearMap.mulLeft K (q (F:=K) (P₀*M) (P₀*N) ((dividedScaled P₀ f)^ℓ))) =
      P₀*((P₀-r)*imageRank (LinearMap.mulLeft K b)+
        r*imageRank (LinearMap.mulLeft K (coarseDiff (F:=K) M N * b))) := by
  dsimp only
  rw [dividedScaled_carry_factor p,map_mul,map_pow,←coarseMap_q]
  have pos : 0 < p^a := pow_pos (Fact.out : p.Prime).pos _
  exact tilted_product_rank p a M N _ (Nat.mod_lt _ pos) _

#print axioms aligned_divided_power_rank
end
end PrimeGeneral
