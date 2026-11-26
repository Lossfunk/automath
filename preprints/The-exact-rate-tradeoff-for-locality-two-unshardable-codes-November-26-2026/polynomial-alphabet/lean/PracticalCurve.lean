import FieldTower
import CurvePolynomial

namespace PrescribedRS
open Unshardable

theorem prime_power_square_curve (p a k r : ℕ) [Fact p.Prime]
    (ha : 0 < a) (hr : 0 < r) (hn : k+r ≤ p^a) (hQ : 3 ≤ p^a) :
    let K := GaloisField p (a*2)
    letI : Fintype K := Fintype.ofFinite _
    ∃ C : (Input k r → K) →ₗ[K] (Block k r → K),
      LocalityTwo C ∧ MDS C ∧
      ∀ t b : ℕ, 0<t → t<k → 1≤b → b≤r →
        t≤balancedTop (k+r) r b → balancedTop (k+r) r (b-1)<t →
        (∀ T : Finset (Block k r), T.card=t → (determined C T).card+b≤t) ∧
        (∃ T : Finset (Block k r), T.card=t ∧ (determined C T).card+b=t) := by
  let F := GaloisField p a
  let K := GaloisField p (a*2)
  letI : Algebra F K := towerAlg p a 2 ha (by decide)
  letI : Fintype K := Fintype.ofFinite _
  letI : Fintype F := Fintype.ofFinite _
  have hf : Fintype.card F = p^a := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p a ha.ne'
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Block k r) ≤ Fintype.card F from by
      rw [card_output k r hr,hf]
      exact hn)
  obtain ⟨u,w,hu,hw,huw⟩ := two_nonzero (show 3 ≤ Fintype.card F from hf.symm ▸ hQ)
  let B : Basis (Fin 2) F K := Module.finBasisOfFinrankEq _ _
    (tower_finrank p a 2 ha (by decide))
  exact square_alphabet_curve k r hr B x x.injective u w hu hw huw

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem alphabet_22_bits : Nat.card (GaloisField 2 22) = 4194304 := by
  rw [GaloisField.card 2 22 (by decide)]
  decide

theorem sixty_two_over_22_bits :
    let K := GaloisField 2 22
    letI : Fintype K := Fintype.ofFinite _
    ∃ C : (Input 1024 64 → K) →ₗ[K] (Block 1024 64 → K),
      LocalityTwo C ∧ MDS C ∧
      (∀ T : Finset (Block 1024 64), T.card=1023 → (determined C T).card≤962) ∧
      (∃ T : Finset (Block 1024 64), T.card=1023 ∧ (determined C T).card=962) := by
  let K := GaloisField 2 22
  letI : Fintype K := Fintype.ofFinite _
  obtain ⟨C,hL,hM,hC⟩ := prime_power_square_curve 2 11 1024 64
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hU, T, hT, hEq⟩ := hC 1023 61 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  refine ⟨C,hL,hM,?_,T,hT,by omega⟩
  intro U hsize
  have h := hU U hsize
  omega

#print axioms prime_power_square_curve
#print axioms alphabet_22_bits
#print axioms sixty_two_over_22_bits
end PrescribedRS

namespace PrescribedRS
open Unshardable

theorem fixed_design_dominance {A : Type*} [Fintype A]
    (p a ell k n : ℕ) [Fact p.Prime] (ha : 0 < a) (he : 0 < ell)
    (hn : n ≤ p^a) (hQ : 3 ≤ p^a)
    (C : (Fin k → A) → Fin n → A) (hA : 1 < Fintype.card A)
    (S : Fin k → Finset (Fin n)) (hS : ∀ i, (S i).card ≤ ell)
    (hrec : ∀ i, Determines C (S i) i) :
    let F := GaloisField p a
    let K := GaloisField p (a*ell)
    letI := towerAlg p a ell ha he
    ∃ x : Fin n → F, Function.Injective x ∧
      ∃ e : (Fin k → K) ≃ₗ[K] (Fin k → K),
        (∀ (T : Finset (Fin n)) (_ : T.card < k) (i : Fin k),
          determines (fun m => evalCode x (e m)) T i ↔ S i ⊆ T) ∧
        (∀ (T : Finset (Fin n)) (_ : k ≤ T.card) (b c : Fin k → K),
          agrees (fun m => evalCode x (e m)) T b c → b = c) ∧
        ∀ (T : Finset (Fin n)) (_ : T.card < k) (i : Fin k),
          determines (fun m => evalCode x (e m)) T i → Determines C T i := by
  letI := towerAlg p a ell ha he
  obtain ⟨x,hx,e,hsmall,hbig⟩ := prime_power_reed_solomon p a ell k n ha he hn hQ
    S hS (hall_necessary_nonlinear C hA S hrec)
  refine ⟨x,hx,e,hsmall,hbig,?_⟩
  intro T hT i h
  exact determines_mono C ((hsmall T hT i).mp h) i (hrec i)

#print axioms fixed_design_dominance
end PrescribedRS
