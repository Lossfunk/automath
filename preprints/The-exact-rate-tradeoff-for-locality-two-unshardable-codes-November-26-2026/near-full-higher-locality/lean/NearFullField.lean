import NearFull
import PracticalCurve

open Finset
open scoped BigOperators
namespace Unshardable
open PrescribedRS

theorem prime_layout {M V : Type*} [Fintype M] [Fintype V] [DecidableEq V]
    (p a ell : ℕ) [Fact p.Prime] (ha : 0<a) (he : 0<ell)
    (hn : Fintype.card V≤p^a) (hQ : 3≤p^a)
    (S : M→Finset V) (hs : ∀ i, (S i).card≤ell)
    (v : M→V) (hv : Function.Injective v) (hsv : ∀ i, v i∈S i) :
    let K := GaloisField p (a*ell)
    letI : Fintype K := Fintype.ofFinite _
    ∃ C : (M→K) →ₗ[K] (V→K), Locality C ell ∧ MDS C ∧
      (∀ (T : Finset V) (_ : T.card<Fintype.card M) (i : M),
        Determines C T i ↔ S i⊆T) ∧
      (∀ (T : Finset V) (_ : Fintype.card M≤T.card) (b c : M→K),
        (∀ j∈T, C b j=C c j) → b=c) := by
  let F := GaloisField p a
  let K := GaloisField p (a*ell)
  letI : Algebra F K := towerAlg p a ell ha he
  letI : Fintype K := Fintype.ofFinite _
  letI : Fintype F := Fintype.ofFinite _
  have hf : Fintype.card F = p^a := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p a ha.ne'
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V≤Fintype.card F from hf.symm ▸ hn)
  obtain ⟨u,w,hu,hw,huw⟩ := two_nonzero (show 3≤Fintype.card F from hf.symm ▸ hQ)
  let B : Basis (Fin ell) F K := Module.finBasisOfFinrankEq F K
    (tower_finrank p a ell ha he)
  obtain ⟨C,hsmall,hbig⟩ := realized_layout B he x x.injective S hs v hv hsv u w hu hw huw
  refine ⟨C,?_,?_,hsmall,hbig⟩
  · intro i
    refine ⟨S i, hs i, ?_⟩
    by_cases h : (S i).card < Fintype.card M
    · exact (hsmall (S i) h i).mpr (fun _ hx => hx)
    · intro b c hc
      exact congrFun (hbig (S i) (by omega) b c hc) i
  · intro T hT i b c hc
    exact congrFun (hbig T hT b c hc) i

#print axioms prime_layout
end Unshardable
