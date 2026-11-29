import QuadraticSupport

namespace PrescribedRS
open Matrix Polynomial
open scoped BigOperators

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable {k n : ℕ}

noncomputable def quadRows (x : Fin n → F) (a b c : Fin k → Fin n)
    (theta : K) (lam w : Fin k → F) : Matrix (Fin k) (Fin k) K :=
  Matrix.of fun i j =>
    algebraMap F K (w i) * (algebraMap F K (x (a i))) ^ j.val +
    (algebraMap F K (lam i) * theta) * (algebraMap F K (x (b i))) ^ j.val +
    (1+theta) * (algebraMap F K (x (c i))) ^ j.val

theorem quadRows_eval (x : Fin n → F) (a b c : Fin k → Fin n)
    (theta : K) (lam w : Fin k → F) (p : Fin k → K) (i : Fin k) :
    (quadRows x a b c theta lam w).mulVec p i =
      algebraMap F K (w i) * evalCode x p (a i) +
      (algebraMap F K (lam i) * theta) * evalCode x p (b i) +
      (1+theta) * evalCode x p (c i) := by
  simp only [quadRows, Matrix.mulVec, dotProduct, Matrix.of_apply, evalCode,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem quadRows_choose (x : Fin n → F) (hx : Function.Injective x)
    (a b c : Fin k → Fin n) (ha : Function.Injective a)
    (theta : K) (lam u v : Fin k → F) (huv : ∀ i, u i ≠ v i) :
    ∃ w : Fin k → F, (∀ i, w i = u i ∨ w i = v i) ∧
      (quadRows x a b c theta lam w).det ≠ 0 := by
  let A : Matrix (Fin k) (Fin k) K := Matrix.vandermonde fun i =>
    algebraMap F K (x (a i))
  let B := quadRows x a b c theta lam 0
  have hA : A.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr
    ((algebraMap F K).injective.comp (hx.comp ha))
  obtain ⟨w,hw,h⟩ := pivotRows_local_choices A B hA u v huv
  refine ⟨w,hw,?_⟩
  convert h using 2
  ext i j
  simp [quadRows,A,B,Matrix.vandermonde_apply,add_assoc,Algebra.smul_def]

theorem quadratic_RS_with_checked_rows
    (x : Fin n → F) (hx : Function.Injective x) (hkn : k ≤ n)
    (a b c : Fin k → Fin n) (ha : Function.Injective a)
    (theta : K) (lam u v : Fin k → F) (huv : ∀ i, u i ≠ v i)
    (hSafe : ∀ i (T : Finset (Fin n)), T.card+1 = k →
      ¬ ({a i,b i,c i} : Finset (Fin n)) ⊆ T → ∀ w : F, (w = u i ∨ w = v i) →
      algebraMap F K (w * (locator x T).eval (x (a i)) + (locator x T).eval (x (c i))) +
      algebraMap F K (lam i * (locator x T).eval (x (b i)) +
        (locator x T).eval (x (c i))) * theta ≠ 0) :
    ∃ e : (Fin k → K) ≃ₗ[K] (Fin k → K),
      (∀ (T : Finset (Fin n)) (_ : T.card < k) (i : Fin k),
        determines (fun m => evalCode x (e m)) T i ↔ ({a i,b i,c i} : Finset _) ⊆ T) ∧
      (∀ (T : Finset (Fin n)) (_ : k ≤ T.card) (p q : Fin k → K),
        agrees (fun m => evalCode x (e m)) T p q → p = q) := by
  classical
  obtain ⟨w,hw,hdet⟩ := quadRows_choose x hx a b c ha theta lam u v huv
  let A := quadRows x a b c theta lam w
  have hUnit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet)
  let L := Matrix.toLin' A
  have he : Function.Bijective L :=
    ⟨Matrix.mulVec_injective_of_isUnit hUnit, (Matrix.mulVec_surjective_iff_isUnit.mpr hUnit)⟩
  let f := LinearEquiv.ofBijective L he
  refine ⟨f.symm,?_,?_⟩
  · intro T hT i
    constructor
    · intro h
      by_contra hnot'
      obtain ⟨j,hj,hjT⟩ := Finset.not_subset.mp hnot'
      have hSub : T ⊆ (Finset.univ : Finset (Fin n)).erase j := by
        intro l hl
        exact Finset.mem_erase.mpr ⟨fun he => hjT (he ▸ hl),Finset.mem_univ _⟩
      obtain ⟨U,hTU,hUS,hU⟩ := Finset.exists_subsuperset_card_eq hSub
        (show T.card ≤ k-1 by omega)
        (show k-1 ≤ ((Finset.univ : Finset (Fin n)).erase j).card by simp; omega)
      have hTop : U.card+1=k := by omega
      have hLt : U.card<k := by omega
      have hMiss : ¬ ({a i,b i,c i} : Finset (Fin n)) ⊆ U :=
        fun hs => (Finset.mem_erase.mp (hUS (hs hj))).1 rfl
      let p : Fin k → K := fun j => algebraMap F K ((locator x U).coeff j.val)
      have hag : agrees (fun m => evalCode x (f.symm m)) T (f p) (f 0) := by
        intro j hj
        change evalCode x (f.symm (f p)) j = evalCode x (f.symm (f 0)) j
        rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,
          evalCode_locator x U hLt, (locator_zero_iff x hx U j).mpr (hTU hj)]
        simp [evalCode]
      have heq := h (f p) (f 0) hag
      have hrow : A.mulVec p i = 0 := by
        change A.mulVec p i = A.mulVec 0 i at heq
        simpa using heq
      change (quadRows x a b c theta lam w).mulVec p i = 0 at hrow
      rw [quadRows_eval,evalCode_locator x U hLt,evalCode_locator x U hLt,
        evalCode_locator x U hLt] at hrow
      apply hSafe i U hTop hMiss _ (hw i)
      rw [← hrow]
      simp only [map_add,map_mul]
      ring
    · intro hs p q hpq
      have hA := hpq (a i) (hs (by simp))
      have hB := hpq (b i) (hs (by simp))
      have hC := hpq (c i) (hs (by simp))
      have h₁ (m : Fin k → K) : A.mulVec (f.symm m) i = m i := by
        change f (f.symm m) i = m i
        rw [LinearEquiv.apply_symm_apply]
      rw [← h₁ p, ← h₁ q]
      simp only [A,quadRows_eval,hA,hB,hC]
  · intro T hT p q hag
    exact f.symm.injective (evalCode_mds x hx T hT _ _ hag)

#print axioms quadratic_RS_with_checked_rows

/-- An alphabet reduction governed only by the number of survivor rays
that miss an entire triple. The count criterion is independent of locator
ratios or coincidences among base-field evaluations. -/
theorem quadratic_RS_of_count [Fintype F]
    (x : Fin n → F) (hx : Function.Injective x) (hkn : k ≤ n)
    (a b c : Fin k → Fin n) (ha : Function.Injective a)
    (hab : ∀ i, a i ≠ b i) (hac : ∀ i, a i ≠ c i) (hbc : ∀ i, b i ≠ c i)
    (theta : K) (hnt : theta ∉ Set.range (algebraMap F K))
    (hcount : (n-3).choose (k-1) < (Fintype.card F - 1) * (Fintype.card F - 2)) :
    ∃ e : (Fin k → K) ≃ₗ[K] (Fin k → K),
      (∀ (T : Finset (Fin n)) (_ : T.card < k) (i : Fin k),
        determines (fun m => evalCode x (e m)) T i ↔ ({a i,b i,c i} : Finset _) ⊆ T) ∧
      (∀ (T : Finset (Fin n)) (_ : k ≤ T.card) (p q : Fin k → K),
        agrees (fun m => evalCode x (e m)) T p q → p = q) := by
  classical
  let z (i : Fin k) (T : Finset (Fin n)) :=
    ((locator x T).eval (x (a i)),(locator x T).eval (x (b i)),(locator x T).eval (x (c i)))
  have hc (i : Fin k) : ∃ lam u v : F, lam ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧
      ∀ (T : Finset (Fin n)), T.card + 1 = k →
        ¬ ({a i,b i,c i} : Finset (Fin n)) ⊆ T → ∀ t : F, t = u ∨ t = v →
        algebraMap F K (t*(z i T).1+(z i T).2.2) +
          algebraMap F K (lam*(z i T).2.1+(z i T).2.2) * theta ≠ 0 := by
    let S : Finset (Fin n) := {a i,b i,c i}
    let P := ((Finset.univ : Finset (Fin n)) \ S).powersetCard (k-1)
    have hS : S.card = 3 := by
      unfold S
      rw [Finset.card_insert_of_not_mem,Finset.card_insert_of_not_mem,Finset.card_singleton]
      · simp [hbc i]
      · simp [hab i,hac i]
    have hP : P.card = (n-3).choose (k-1) := by
      simp [P,Finset.card_powersetCard,Finset.card_sdiff (Finset.subset_univ _),hS]
    obtain ⟨lam,u,v,hl,hu,hv,huv,h⟩ :=
      quadratic_avoid P (z i) (by rwa [hP]) theta (theta_separates theta hnt)
    refine ⟨lam,u,v,hl,hu,hv,huv,?_⟩
    intro T hT hMiss t ht hzero
    obtain ⟨j,hj,hjT⟩ := Finset.not_subset.mp hMiss
    have hNot : (z i T).1 ≠ 0 ∨ (z i T).2.1 ≠ 0 ∨ (z i T).2.2 ≠ 0 := by
      by_contra! hZ
      have hA := (locator_zero_iff x hx T (a i)).mp hZ.1
      have hB := (locator_zero_iff x hx T (b i)).mp hZ.2.1
      have hC := (locator_zero_iff x hx T (c i)).mp hZ.2.2
      have hSub : S ⊆ T := by
        intro v hv
        simp only [S,Finset.mem_insert,Finset.mem_singleton] at hv
        rcases hv with rfl|rfl|rfl <;> assumption
      exact hjT (hSub hj)
    have ht0 : t ≠ 0 := by rcases ht with rfl|rfl <;> assumption
    obtain ⟨hA,hB,hC,_,_⟩ :=
      quadratic_bad_pair theta (theta_separates theta hnt) _ _ _ _ _ ht0 hl hNot hzero
    have hIn : T ∈ P := by
      apply Finset.mem_powersetCard.mpr
      refine ⟨?_,by omega⟩
      intro j hj
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
      intro hjS
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hjS
      rcases hjS with rfl|rfl|rfl
      · exact hA ((locator_zero_iff x hx T _).mpr hj)
      · exact hB ((locator_zero_iff x hx T _).mpr hj)
      · exact hC ((locator_zero_iff x hx T _).mpr hj)
    exact h T hIn (by
      intro hz
      simp [hz] at hNot) t ht hzero
  choose lam u v _ _ _ hv hs using hc
  exact quadratic_RS_with_checked_rows x hx hkn a b c ha theta lam u v hv hs

#print axioms quadratic_RS_of_count

theorem avoid_count_three_four (k n q : ℕ) (hk : 0 < k) (hq : n ≤ q)
    (hr : n = k+3 ∨ n = k+4) :
    (n-3).choose (k-1) < (q-1)*(q-2) := by
  have hq2 : 0 < q-2 := by rcases hr with h|h <;> omega
  rcases hr with h|h
  · rw [Nat.choose_symm_of_eq_add (show n-3 = k-1+1 by omega),Nat.choose_one_right]
    calc
      n-3 < q-1 := by omega
      _ ≤ (q-1)*(q-2) := by simpa using Nat.mul_le_mul_left (q-1) (show 1 ≤ q-2 by omega)
  · rw [Nat.choose_symm_of_eq_add (show n-3 = k-1+2 by omega),Nat.choose_two_right]
    calc
      _ ≤ (n-3)*(n-3-1) := Nat.div_le_self _ _
      _ ≤ (n-3)*(q-2) := Nat.mul_le_mul_left _ (by omega)
      _ < (q-1)*(q-2) := Nat.mul_lt_mul_of_pos_right (by omega) hq2

theorem quadratic_RS_at_three_four [Fintype F] [Fintype K]
    (x : Fin n → F) (hx : Function.Injective x)
    (hk : 0 < k) (hq : n ≤ Fintype.card F) (hr : n = k+3 ∨ n = k+4)
    (hF : Fintype.card F < Fintype.card K)
    (a b c : Fin k → Fin n) (ha : Function.Injective a)
    (hab : ∀ i, a i ≠ b i) (hac : ∀ i, a i ≠ c i) (hbc : ∀ i, b i ≠ c i) :
    ∃ e : (Fin k → K) ≃ₗ[K] (Fin k → K),
      (∀ (T : Finset (Fin n)) (_ : T.card < k) (i : Fin k),
        determines (fun m => evalCode x (e m)) T i ↔ ({a i,b i,c i} : Finset _) ⊆ T) ∧
      (∀ (T : Finset (Fin n)) (_ : k ≤ T.card) (p q : Fin k → K),
        agrees (fun m => evalCode x (e m)) T p q → p = q) := by
  classical
  have hex : ∃ theta : K, theta ∉ Set.range (algebraMap F K) := by
    by_contra! H
    exact (not_le_of_gt hF) (Fintype.card_le_of_surjective (algebraMap F K) H)
  obtain ⟨theta,ht⟩ := hex
  exact quadratic_RS_of_count x hx (by rcases hr with h|h <;> omega)
    a b c ha hab hac hbc theta ht (avoid_count_three_four k n _ hk hq hr)

#print axioms quadratic_RS_at_three_four
end PrescribedRS
