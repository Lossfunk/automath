import QuadraticRS

namespace Unshardable
open PrescribedRS
open scoped BigOperators

noncomputable def coeffEval {F K : Type*} [Field F] [Field K] [Algebra F K]
    {k n : ℕ} (x : Fin n → F) : (Fin k → K) →ₗ[K] (Fin n → K) where
  toFun := evalCode x
  map_add' a b := by
    funext i
    simp [evalCode, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' s a := by
    funext i
    simp [evalCode, Pi.smul_apply, mul_assoc, Finset.mul_sum]

theorem prime_quadratic_layout {k n : ℕ} (p d : ℕ) [Fact p.Prime]
    (hd : 0 < d) (hk : 0 < k) (hq : n ≤ p^d) (hr : n=k+3 ∨ n=k+4)
    (a b c : Fin k → Fin n) (ha : Function.Injective a)
    (hab : ∀ i, a i ≠ b i) (hac : ∀ i, a i ≠ c i) (hbc : ∀ i, b i ≠ c i) :
    let K := GaloisField p (d*2)
    letI : Fintype K := Fintype.ofFinite _
    ∃ C : (Fin k → K) →ₗ[K] (Fin n → K), Locality C 3 ∧ MDS C ∧
      (∀ (T : Finset (Fin n)), T.card < k → ∀ i,
        Determines C T i ↔ ({a i,b i,c i} : Finset _) ⊆ T) ∧
      (∀ (T : Finset (Fin n)), k ≤ T.card → ∀ m m' : Fin k → K,
        (∀ j ∈ T, C m j = C m' j) → m = m') := by
  let F := GaloisField p d
  let K := GaloisField p (d*2)
  letI : Algebra F K := towerAlg p d 2 hd (by decide)
  letI : Fintype F := Fintype.ofFinite _
  letI : Fintype K := Fintype.ofFinite _
  have hf : Fintype.card F = p^d := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p d hd.ne'
  have hK : Fintype.card K = p^(d*2) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p (d*2) (by omega)
  have hFK : Fintype.card F < Fintype.card K := by
    rw [hf,hK]
    exact Nat.pow_lt_pow_right (show p.Prime from Fact.out).one_lt (by omega)
  obtain ⟨x : Fin n ↪ F⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card F by simpa [hf] using hq)
  obtain ⟨e,hs,hb⟩ := quadratic_RS_at_three_four x x.injective hk
    (by simpa [hf] using hq) hr hFK a b c ha hab hac hbc
  let C := (coeffEval x).comp e.toLinearMap
  have hsmall (T : Finset (Fin n)) (h : T.card < k) (i : Fin k) :
      Determines C T i ↔ ({a i,b i,c i} : Finset _) ⊆ T := hs T h i
  have hbig (T : Finset (Fin n)) (h : k ≤ T.card) (m m' : Fin k → K)
      (heq : ∀ j ∈ T, C m j = C m' j) : m=m' := hb T h m m' heq
  refine ⟨C,?_,?_,hsmall,hbig⟩
  · intro i
    let S : Finset (Fin n) := {a i,b i,c i}
    have hS : S.card ≤ 3 := by
      unfold S
      exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
    refine ⟨S,hS,?_⟩
    by_cases h : S.card < k
    · exact (hsmall S h i).mpr (by rfl)
    · intro m m' heq
      exact congrFun (hbig S (by omega) m m' heq) i
  · intro T hT i m m' heq
    exact congrFun (hbig T (by simpa using hT) m m' heq) i

#print axioms prime_quadratic_layout

theorem prime_quadratic_gap {k n : ℕ} (p d r s : ℕ) [Fact p.Prime]
    (hd : 0 < d) (hk : 0 < k) (hq : n ≤ p^d) (hn : n=k+r)
    (hr : r=3 ∨ r=4)
    (S : Fin k → Finset (Fin n)) (hS : ∀ i, (S i).card ≤ 3)
    (a : Fin k → Fin n) (ha : Function.Injective a) (haS : ∀ i, a i ∈ S i)
    (hcov : ∀ E : Finset (Fin n), E.card = r+1 → s ≤ (affected S E).card) :
    let K := GaloisField p (d*2)
    letI : Fintype K := Fintype.ofFinite _
    ∃ C : (Fin k → K) →ₗ[K] (Fin n → K), Locality C 3 ∧ MDS C ∧ GapAt C s := by
  let K := GaloisField p (d*2)
  letI : Fintype K := Fintype.ofFinite _
  have hn3 : 3 ≤ n := by rcases hr with h|h <;> omega
  have hTriple (i : Fin k) : ∃ b c : Fin n, a i ≠ b ∧ a i ≠ c ∧ b ≠ c ∧
      S i ⊆ ({a i,b,c} : Finset (Fin n)) := by
    obtain ⟨T,hi,_,hT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ (S i))
      (hS i) (by simpa using hn3)
    have haT := hi (haS i)
    have hd : (T.erase (a i)).card = 2 := by rw [Finset.card_erase_of_mem haT,hT]
    obtain ⟨b,c,hbc,heq⟩ := Finset.card_eq_two.mp hd
    have hb : b ∈ T.erase (a i) := by simp [heq]
    have hc : c ∈ T.erase (a i) := by simp [heq]
    refine ⟨b,c,(Finset.mem_erase.mp hb).1.symm,(Finset.mem_erase.mp hc).1.symm,hbc,?_⟩
    have hE : insert (a i) (T.erase (a i)) = T := Finset.insert_erase haT
    rw [heq] at hE
    rw [hE]
    exact hi
  choose b c hab hac hbc hsub using hTriple
  have hr' : n=k+3 ∨ n=k+4 := by rcases hr with h|h <;> simp_all
  obtain ⟨C,hl,hm,hs,hb⟩ := prime_quadratic_layout p d hd hk hq hr' a b c ha hab hac hbc
  refine ⟨C,hl,hm,gap_from_layout C (fun i => {a i,b i,c i}) r s (by simpa using hn)
    (fun T hT i => hs T (by simpa using hT) i)
    (fun T hT => hb T (by simpa using hT)) ?_⟩
  intro E hE
  refine (hcov E hE).trans (Finset.card_le_card ?_)
  intro i hi
  obtain ⟨j,hj,hjS⟩ := (mem_affected S E i).mp hi
  exact (mem_affected (fun i => {a i,b i,c i}) E i).mpr ⟨j,hj,hsub i hjS⟩

#print axioms prime_quadratic_gap
end Unshardable
