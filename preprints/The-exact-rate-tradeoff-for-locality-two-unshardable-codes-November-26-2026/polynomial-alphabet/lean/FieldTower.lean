import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.GeomSum
import PrescribedRS

namespace PrescribedRS
open Polynomial
open scoped Polynomial BigOperators

variable (p a ell : ℕ) [Fact p.Prime]

theorem tower_poly_dvd :
    (X ^ p^a - X : (ZMod p)[X]) ∣ (X ^ p^(a*ell) - X) := by
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  have fact (q : ℕ) (hq : 0 < q) :
      (X ^ q - X : (ZMod p)[X]) = X * (X ^ (q-1) - 1) := by
    conv_lhs => rw [show q = (q-1)+1 by omega, pow_succ']
    ring
  rw [fact _ (pow_pos hp _), fact _ (pow_pos hp _)]
  obtain ⟨b,hb⟩ := nat_pow_one_sub_dvd_pow_mul_sub_one p a ell
  have hh : p^(a*ell)-1 = (p^a-1)*b := hb
  have hd : (X ^ (p^a-1) - 1 : (ZMod p)[X]) ∣
    (X ^ (p^(a*ell)-1) - 1) := by
    rw [hh]
    exact pow_one_sub_dvd_pow_mul_sub_one _ _ _
  exact mul_dvd_mul_left _ hd

noncomputable def towerAlg (ha : 0 < a) (he : 0 < ell) :
    Algebra (GaloisField p a) (GaloisField p (a*ell)) := by
  let f : (ZMod p)[X] := X ^ p^a - X
  let g : (ZMod p)[X] := X ^ p^(a*ell) - X
  have hgcard : Nat.card (GaloisField p (a*ell)) = p^(a*ell) :=
    GaloisField.card p _ (Nat.ne_of_gt (mul_pos ha he))
  letI : Fintype (GaloisField p (a*ell)) := Fintype.ofFinite _
  have hq : 1 < p^(a*ell) := by
    rw [← hgcard, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hnon : g ≠ 0 := by
    intro h0
    have hdeg := Polynomial.natDegree_sub_eq_left_of_natDegree_lt
      (p := (X ^ p^(a*ell) : (ZMod p)[X])) (q := X) (by simpa using hq)
    change (X ^ p^(a*ell) - X : (ZMod p)[X]) = 0 at h0
    rw [h0, Polynomial.natDegree_zero, Polynomial.natDegree_X_pow] at hdeg
    omega
  have hfs : f.Splits (algebraMap (ZMod p) (GaloisField p (a*ell))) :=
    Polynomial.splits_of_splits_of_dvd _ hnon
      (IsSplittingField.splits (GaloisField p (a*ell)) g)
      (tower_poly_dvd p a ell)
  exact (IsSplittingField.lift (L := GaloisField p a) f hfs).toRingHom.toAlgebra

theorem tower_finrank (ha : 0 < a) (he : 0 < ell) :
    letI := towerAlg p a ell ha he
    Module.finrank (GaloisField p a) (GaloisField p (a*ell)) = ell := by
  let F := GaloisField p a
  let K := GaloisField p (a*ell)
  letI : Algebra F K := towerAlg p a ell ha he
  letI : Fintype F := Fintype.ofFinite _
  letI : Fintype K := Fintype.ofFinite _
  have hf : Fintype.card F = p^a := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p _ ha.ne'
  have hk : Fintype.card K = p^(a*ell) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p _ (Nat.ne_of_gt (mul_pos ha he))
  have h := Module.card_eq_pow_finrank (K := F) (V := K)
  apply Nat.pow_right_injective (show 2 ≤ p^a by
    exact hf ▸ Fintype.one_lt_card)
  change (p^a) ^ Module.finrank F K = (p^a)^ell
  rw [← hf, ← h, hk, hf, Nat.pow_mul]

#print axioms tower_finrank
end PrescribedRS

namespace PrescribedRS

theorem two_nonzero {F : Type*} [Field F] [Fintype F] (hF : 3 ≤ Fintype.card F) :
    ∃ u v : F, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v := by
  classical
  have hcard : ({0,1} : Finset F).card < Fintype.card F := by
    simp [Finset.card_pair, zero_ne_one]
    omega
  have hex : ∃ a : F, a ∉ ({0,1} : Finset F) := by
    by_contra! hh
    have hd := Finset.card_le_card (show (Finset.univ : Finset F) ⊆ {0,1} from fun a _ => hh a)
    rw [Finset.card_univ] at hd
    omega
  obtain ⟨a,ha⟩ := hex
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  exact ⟨1,a,one_ne_zero,ha.1,Ne.symm ha.2⟩

theorem prime_power_reed_solomon (p a ell k n : ℕ) [Fact p.Prime]
    (ha : 0 < a) (he : 0 < ell) (hn : n ≤ p^a) (hQ : 3 ≤ p^a)
    (S : Fin k → Finset (Fin n)) (hS : ∀ i, (S i).card ≤ ell)
    (hHall : ∀ I : Finset (Fin k), I.card ≤ (I.biUnion S).card) :
    let F := GaloisField p a
    let K := GaloisField p (a*ell)
    letI := towerAlg p a ell ha he
    ∃ x : Fin n → F, Function.Injective x ∧
      ∃ e : (Fin k → K) ≃ₗ[K] (Fin k → K),
        (∀ (T : Finset (Fin n)) (_ : T.card < k) (i : Fin k),
          determines (fun m => evalCode x (e m)) T i ↔ S i ⊆ T) ∧
        (∀ (T : Finset (Fin n)) (_ : k ≤ T.card) (b c : Fin k → K),
          agrees (fun m => evalCode x (e m)) T b c → b = c) := by
  let F := GaloisField p a
  let K := GaloisField p (a*ell)
  letI : Algebra F K := towerAlg p a ell ha he
  letI : Fintype F := Fintype.ofFinite _
  have hf : Fintype.card F = p^a := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p _ ha.ne'
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card F from by simpa [hf] using hn)
  obtain ⟨u,w,hu,hw,huw⟩ := two_nonzero (show 3 ≤ Fintype.card F from hf.symm ▸ hQ)
  let B : Basis (Fin ell) F K := Module.finBasisOfFinrankEq F K (tower_finrank p a ell ha he)
  exact ⟨x,x.injective,realizes_hall B he x x.injective S hS hHall u w hu hw huw⟩

#print axioms prime_power_reed_solomon
end PrescribedRS
