import LocalCompression
import GroupWeights


open Polynomial Finset ToeplitzResidues
open scoped Polynomial Matrix BigOperators
namespace ModularToeplitz
variable {F : Type*} [Field F]

abbrev Profile (B : ℕ) := Bool × Bool × Bool × Fin B × Fin B

def profileKey (D L R C c P B : ℕ) (hB : 0<B) (r : Fin D) : Profile B :=
  (decide (r.val<(c+C-R)%D), decide (r.val<(c+C)%D), decide (r.val<(L*(D-1)+C)%D),
    ⟨(r.val/P)%B,Nat.mod_lt _ hB⟩, ⟨(r.val%P)%B,Nat.mod_lt _ hB⟩)

theorem profile_count (D L R C c P B : ℕ) (hB : 0<B) :
    (classes (profileKey D L R C c P B hB)).card ≤ 8*B*B := by
  have h := classes_card (profileKey D L R C c P B hB)
  rw [show Fintype.card (Profile B)=8*B*B by simp [Profile,Fintype.card_prod]; ring] at h
  exact h

lemma profile_same {p : ℕ} [Fact p.Prime] [CharP F p]
    (e a h L R C c : ℕ) (he : 0<e) (co : e.Coprime (p^a)) (hL : L≤p^h)
    (r s : Fin (e*p^a))
    (hk : profileKey (e*p^a) L R C c (p^a) (p^h)
        (pow_pos (Fact.out : p.Prime).pos _) r =
      profileKey (e*p^a) L R C c (p^a) (p^h)
        (pow_pos (Fact.out : p.Prime).pos _) s) :
    let P := p^a
    let D := e*P
    let S := positions D L R C c
    let hP : 0<P := pow_pos (Fact.out : p.Prime).pos _
    (LinearMap.range (locLin (F:=F) S L (crtIndex he hP r)) =
      LinearMap.range (locLin (F:=F) S L (crtIndex he hP s))) ∧
    (locFiber S (crtIndex he hP r)).card = (locFiber S (crtIndex he hP s)).card ∧
    parameterLin (F:=F) (L:=L) (crtIndex he hP r).2 =
      parameterLin (F:=F) (L:=L) (crtIndex he hP s).2 := by
  intro P D S hP
  have h₁ := congrArg (fun q : Profile (p^h) => q.1) hk
  have h₂ := congrArg (fun q : Profile (p^h) => q.2.1) hk
  have h₃ := congrArg (fun q : Profile (p^h) => q.2.2.1) hk
  simp only [profileKey, decide_eq_decide] at h₁ h₂ h₃
  have h₄ := congrArg (fun q : Profile (p^h) => q.2.2.2.1.val) hk
  have h₅ := congrArg (fun q : Profile (p^h) => q.2.2.2.2.val) hk
  have hQ : quotientPattern S D r = quotientPattern S D s := pattern_same_in_bucket _ _ _ _ _ r s h₁ h₂ h₃
  refine ⟨?_,?_,?_⟩
  · rw [column_range_eq S e a h L he co hL r, column_range_eq S e a h L he co hL s]
    change pascalSpan L (distinctCols (quotientPattern S D r) e (p^h) (r.val/P)) =
      pascalSpan L (distinctCols (quotientPattern S D s) e (p^h) (s.val/P))
    rw [hQ]
    congr 1
    simp only [distinctCols]
    congr 1
    funext q
    rw [Nat.add_mod (r.val/P), Nat.add_mod (s.val/P)]
    exact congrArg (fun k => (k+(e*q)%(p^h))%(p^h)) h₄
  · rw [pairFiber_eq he hP co, pairFiber_eq he hP co, ← quotientPattern_card, ← quotientPattern_card,hQ]
  · exact parameter_period_any a h L hL _ _ h₅

theorem compressed_nullity {p : ℕ} [Fact p.Prime] [CharP F p]
    (e a h L R C c : ℕ) (he : 0<e) (hn : (e:F) ≠ 0) (co : e.Coprime (p^a))
    (hL : L≤p^h) (hR : R≤c+C) :
    let P := p^a
    let B := p^h
    let D := e*P
    let S := positions D L R C c
    let hP : 0<P := pow_pos (Fact.out : p.Prime).pos _
    let key := profileKey D L R C c P B (pow_pos (Fact.out : p.Prime).pos _)
    let span (r : Fin D) : Submodule F (Fin L → F) :=
      pascalSpan L (distinctCols (quotientPattern S D r) e B (r.val/P))
    Module.finrank F (LinearMap.ker (Matrix.mulVecLin
      (ToeplitzResidues.toeplitz (R:=R) (C:=C) ((ToeplitzResidues.geom D : F[X])^L) c))) =
      (∑ k : classes key, weight key k.val *
        ((quotientPattern S D (repr key k)).card - Module.finrank F (span (repr key k)))) +
      Module.finrank F (↥((⨅ k : classes key,
        (span (repr key k)).comap (parameterLin (crtIndex he hP (repr key k)).2)) : Submodule F (Fin L → F))) := by
  intro P B D S hP key Span
  have hbase := modular_nullity (p:=p) e a L R C c he hn hR
  let E := Equiv.ofBijective (crtIndex he hP) (crtIndex_bijective he hP co)
  let n (r : Fin D) := (quotientPattern S D r).card - Module.finrank F (Span r)
  let G (r : Fin D) := (Span r).comap (parameterLin (crtIndex he hP r).2)
  have hSpan (r : Fin D) : LinearMap.range (locLin (F:=F) S L (crtIndex he hP r)) = Span r :=
    column_range_eq S e a h L he co hL r
  have hN (r : Fin D) : Module.finrank F (LinearMap.ker (locLin (F:=F) S L (crtIndex he hP r))) = n r := by
    have t := LinearMap.finrank_range_add_finrank_ker (locLin (F:=F) S L (crtIndex he hP r))
    have hc : (locFiber S (crtIndex he hP r)).card = (quotientPattern S D r).card := by
      rw [pairFiber_eq he hP co,quotientPattern_card]
    rw [hSpan, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hc] at t
    dsimp only [n]
    omega
  have hsum : (∑ i : Fin e × Fin (p^a), Module.finrank F (LinearMap.ker (locLin (F:=F) S L i))) =
      ∑ k : classes key, weight key k.val * n (repr key k) := by
    rw [← E.sum_comp (fun i => Module.finrank F (LinearMap.ker (locLin (F:=F) S L i)))]
    change (∑ r, Module.finrank F (LinearMap.ker (locLin (F:=F) S L (crtIndex he hP r)))) = _
    simp_rw [hN]
    apply weighted_sum
    intro r s hkey
    obtain ⟨h₁,h₂,_⟩ := profile_same (F:=F) e a h L R C c he co hL r s hkey
    rw [hSpan r, hSpan s] at h₁
    rw [pairFiber_eq he hP co, pairFiber_eq he hP co, ← quotientPattern_card,← quotientPattern_card] at h₂
    change (quotientPattern S D r).card = (quotientPattern S D s).card at h₂
    exact congrArg₂ (fun a b : ℕ => a-b) h₂ (congrArg (fun A : Submodule F (Fin L → F) => Module.finrank F A) h₁)
  have hcom : compatible (locLin (F:=F) S L)
      (fun i : Fin e × Fin (p^a) => parameterLin i.2) = ⨅ k : classes key, G (repr key k) := by
    rw [compatible, ← E.surjective.iInf_comp]
    change (⨅ r, (LinearMap.range (locLin (F:=F) S L (crtIndex he hP r))).comap
      (parameterLin (crtIndex he hP r).2)) = _
    simp_rw [hSpan]
    apply compressed_iInf
    intro r s hkey
    obtain ⟨h₁,_,h₃⟩ := profile_same (F:=F) e a h L R C c he co hL r s hkey
    rw [hSpan r,hSpan s] at h₁
    simp only [G,h₁,h₃]
  change _ = (∑ i : Fin e × Fin (p^a), Module.finrank F (LinearMap.ker (locLin (F:=F) S L i))) +
    Module.finrank F (compatible (locLin (F:=F) S L) (fun i : Fin e × Fin (p^a) => parameterLin i.2)) at hbase
  rw [hbase,hsum,hcom]

#print axioms compressed_nullity
#print axioms profile_count
end ModularToeplitz
