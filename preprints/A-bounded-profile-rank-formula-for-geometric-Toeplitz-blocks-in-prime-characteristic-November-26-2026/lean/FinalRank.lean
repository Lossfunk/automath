import Profiles
import ModularPaperBlock

open Polynomial Finset ToeplitzResidues
open scoped Polynomial Matrix BigOperators
namespace ModularToeplitz
variable {F : Type*} [Field F]

/-- Exact rank of Noferini's published homogeneous block in prime characteristic.
The bounded profile and column counts are part of the same checked statement. -/
theorem compressed_paper_rank {p : ℕ} [Fact p.Prime] [CharP F p]
    (m n e a h L k : ℕ) (he : 0<e) (hn : (e:F) ≠ 0) (co : e.Coprime (p^a))
    (hL : L≤p^h) (hmn : m ≤ n) (hlo : L*(e*p^a-1)<k) (hhi : k<m+n) :
    let P := p^a
    let B := p^h
    let D := e*P
    let R := uSize m n (k-L*(D-1))
    let C := uSize m n k
    let c := offset n (L*(D-1)) k
    let S := positions D L R C c
    let hP : 0<P := pow_pos (Fact.out : p.Prime).pos _
    let key := profileKey D L R C c P B (pow_pos (Fact.out : p.Prime).pos _)
    let Q (r : Fin D) := quotientPattern S D r
    let cols (r : Fin D) := distinctCols (Q r) e B (r.val/P)
    let V (r : Fin D) : Submodule F (Fin L → F) := pascalSpan L (cols r)
    let K : Submodule F (Fin L → F) :=
      ⨅ t : classes key, (V (repr key t)).comap (parameterLin (crtIndex he hP (repr key t)).2)
    (Module.finrank F (LinearMap.range (Matrix.mulVecLin (modularBlock (F:=F) m n D L k))) =
      C - ((∑ t : classes key, weight key t.val *
        ((Q (repr key t)).card - Module.finrank F (V (repr key t)))) + Module.finrank F K)) ∧
    (classes key).card ≤ 8*B*B ∧ (∀ r : Fin D, (cols r).card ≤ B) := by
  intro P B D R C c S hP key Q cols V K
  refine ⟨?_, profile_count D L R C c P B _, fun r => distinctCols_card_le (Q r) e B _ (pow_pos (Fact.out : p.Prime).pos _)⟩
  have hR : R≤c+C := paper_window_fits hmn hlo hhi
  have hnul := compressed_nullity (p:=p) e a h L R C c he hn co hL hR
  have H := LinearMap.finrank_range_add_finrank_ker
    (Matrix.mulVecLin (modularBlock (F:=F) m n D L k))
  change _ = ((∑ t : classes key, weight key t.val *
    ((Q (repr key t)).card - Module.finrank F (V (repr key t)))) + Module.finrank F K) at hnul
  change _ + Module.finrank F (LinearMap.ker (Matrix.mulVecLin
    (toeplitz (R:=R) (C:=C) ((geom D : F[X])^L) c))) = _ at H
  rw [hnul, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at H
  omega

#print axioms compressed_paper_rank
end ModularToeplitz
