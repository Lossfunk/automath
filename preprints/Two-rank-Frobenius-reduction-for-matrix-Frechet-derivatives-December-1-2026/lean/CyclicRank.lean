import FrobeniusRank

namespace PrimeGeneral
noncomputable section
variable {K : Type*} [Field K]
variable {U W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]

theorem imageRank_of_square (source target : U ≃ₗ[K] W)
    (L : U →ₗ[K] U) (B : W →ₗ[K] W)
    (h : ∀ x, target (L x) = B (source x)) : imageRank L = imageRank B := by
  have maps : target.toLinearMap.comp L = B.comp source.toLinearMap := LinearMap.ext h
  unfold imageRank
  rw [←target.finrank_map_eq (LinearMap.range L),←LinearMap.range_comp,maps,
    LinearMap.range_comp_of_range_eq_top _ source.range]

def rotateResidues (P r : ℕ) (hr : r < P) : Equiv.Perm (Fin P × Fin P) := by
  have e : P-1+1=P := by omega
  let f := finCongr e
  let a : Fin (P-1+1) := f.symm ⟨r,hr⟩
  exact ((f.symm.trans (Equiv.addRight a)).trans f).prodCongr (Equiv.refl _)

theorem rotateResidues_fst (P r : ℕ) (hr : r < P) (i : Fin P × Fin P) :
    (rotateResidues P r hr i).1.val = (i.1.val+r)%P := by
  have e : P-1+1=P := by omega
  change (((finCongr e).symm i.1 + (finCongr e).symm ⟨r,hr⟩)).val = _
  rw [Fin.add_def]
  change (i.1.val+r) % (P-1+1) = (i.1.val+r)%P
  rw [e]

theorem rotateResidues_snd (P r : ℕ) (hr : r < P) (i : Fin P × Fin P) :
    (rotateResidues P r hr i).2 = i.2 := rfl

/-- A residue-cyclic operator can be stripped of its output permutation
before taking rank; only the number of carries matters. -/
theorem cyclic_two_ranks [Module.Finite K W] (P r : ℕ) (hr : r < P)
    (E : U ≃ₗ[K] ((Fin P × Fin P) → W)) (L : U →ₗ[K] U) (B C : W →ₗ[K] W)
    (h : ∀ x i, E (L x) (rotateResidues P r hr i) =
      (if P ≤ i.1.val+r then C else B) (E x i)) :
    imageRank L = P*((P-r)*imageRank B+r*imageRank C) := by
  let V := LinearEquiv.funCongrLeft K W (rotateResidues P r hr)
  have t := imageRank_of_square E (E.trans V) L
    (componentMap (fun i => if P ≤ i.1.val+r then C else B)) (by
      intro x
      funext i
      exact h x i)
  rw [t,two_rank_sum P r hr.le]

#print axioms cyclic_two_ranks
end
end PrimeGeneral
