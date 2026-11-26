import TranslateSpan

open Polynomial Finset
open scoped BigOperators Polynomial Matrix
namespace ToeplitzResidues
variable {F : Type*} [Field F] [CharZero F]

/-- If a common quotient pattern of size a occurs at a+1 distinct residues,
the small matrix has full column rank, so no elimination is necessary. -/
theorem rank_full_of_translated_residues (S : Finset ℕ) (D L a : ℕ) (ha : a<L)
    (r : Fin (a+1) → Fin D) (v : Fin (a+1) → F) (hv : Function.Injective v)
    (p : F[X]) (hp : p≠0) (hdeg : p.natDegree=a)
    (hcount : ∀ i, (fiber S D (r i)).card=a)
    (htranslate : ∀ i, resProduct S D (r i)=taylor (v i) p) :
    (residueMatrix (F:=F) S D L).rank=L := by
  have hmul (k : ℕ) (hk : k<L-a) :
      Submodule.map (multiplyBy ((X:F[X])^k)) (degreeLT F (a+1)) ≤ rowSpace (F:=F) S D L := by
    rw [← translates_span_degree p hp hdeg v hv,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    change X^k*taylor (v i) p∈rowSpace (F:=F) S D L
    rw [← htranslate i,mul_comm]
    apply Submodule.mem_iSup_of_mem (r i)
    apply Submodule.subset_span
    refine ⟨⟨k,?_⟩,rfl⟩
    rw [hcount]
    exact hk
  have hfull : rowSpace (F:=F) S D L = degreeLT F L := by
    apply le_antisymm (rowSpace_le_degreeLT S D L)
    classical
    rw [degreeLT_eq_span_X_pow]
    apply Submodule.span_le.mpr
    rintro _ hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    have hjl := Finset.mem_range.mp hj
    let k := j-a
    have hk : k<L-a := by dsimp [k]; omega
    have he : k+(min j a)=j := by dsimp [k]; omega
    have hmon : ((X:F[X])^(min j a))∈degreeLT F (a+1) := by
      apply mem_degreeLT.mpr
      rw [degree_X_pow]
      exact_mod_cast (show min j a<a+1 by omega)
    refine hmul k hk ⟨X^(min j a),hmon,?_⟩
    change (X:F[X])^k*X^(min j a)=X^j
    rw [←pow_add,he]
  rw [residueMatrix_rank,hfull,(degreeLTEquiv F L).finrank_eq,Module.finrank_pi,Fintype.card_fin]

#print axioms rank_full_of_translated_residues
end ToeplitzResidues
