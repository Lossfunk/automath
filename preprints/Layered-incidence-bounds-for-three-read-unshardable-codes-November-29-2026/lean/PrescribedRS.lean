import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace PrescribedRS
open scoped BigOperators
open Matrix

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable {k n ell : ℕ}

noncomputable def stage (A B : Matrix (Fin k) (Fin k) K)
    (I : Finset (Fin k)) (c : Fin k → F) : Matrix (Fin k) (Fin k) K :=
  Matrix.of (fun i => if i ∈ I then algebraMap F K (c i) • A i + B i else A i)

theorem replace_two (A : Matrix (Fin k) (Fin k) K) (i : Fin k)
    (D : Fin k → K) (hA : A.det ≠ 0) (u v : F) (huv : u ≠ v) :
    ∃ a : F, (a = u ∨ a = v) ∧
      (A.updateRow i (algebraMap F K a • A i + D)).det ≠ 0 := by
  classical
  by_cases hU : (A.updateRow i (algebraMap F K u • A i + D)).det = 0
  · by_cases hV : (A.updateRow i (algebraMap F K v • A i + D)).det = 0
    · exfalso
      simp only [det_updateRow_add, det_updateRow_smul, updateRow_eq_self] at hU hV
      have hh : (algebraMap F K u - algebraMap F K v) * A.det = 0 := by
        linear_combination hU - hV
      exact huv ((algebraMap F K).injective (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hA)))
    · exact ⟨v, Or.inr rfl, hV⟩
  · exact ⟨u, Or.inl rfl, hU⟩

theorem pivotRows (A B : Matrix (Fin k) (Fin k) K)
    (hA : A.det ≠ 0) (u v : F) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    ∃ c : Fin k → F, (∀ i, c i ≠ 0) ∧
      (Matrix.of (fun i => algebraMap F K (c i) • A i + B i)).det ≠ 0 := by
  classical
  have hStage (I : Finset (Fin k)) : ∃ c : Fin k → F, (∀ i, c i ≠ 0) ∧
      (stage A B I c).det ≠ 0 := by
    induction I using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 1, fun _ => one_ne_zero, ?_⟩
      exact hA ∘ (by
        have he : stage A B ∅ (fun _ => (1 : F)) = A := by ext i j; simp [stage]
        rw [he]; exact id)
    | @insert i I hi ih =>
      obtain ⟨c, hc, hcur⟩ := ih
      let cur := stage A B I c
      obtain ⟨a, ha, hnext⟩ := replace_two cur i (B i) hcur u v huv
      have ha0 : a ≠ 0 := by
        rcases ha with rfl|rfl
        · exact hu
        · exact hv
      refine ⟨Function.update c i a, ?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · subst j
          simpa using ha0
        · simpa [Function.update_of_ne hj] using hc j
      · convert hnext using 2
        ext j q
        by_cases hj : j = i
        · subst j
          simp [stage, cur, hi]
        · simp [stage, cur, hj, Function.update_of_ne hj, Matrix.updateRow_ne]
  obtain ⟨c, hc, h⟩ := hStage Finset.univ
  have he : stage A B Finset.univ c = Matrix.of (fun i => algebraMap F K (c i) • A i + B i) := by
    ext i j
    simp [stage]
  exact ⟨c, hc, he ▸ h⟩

#print axioms pivotRows
end PrescribedRS

namespace PrescribedRS
open Matrix Polynomial
open scoped BigOperators
variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable {k n ell : ℕ}

noncomputable def weight (B : Basis (Fin ell) F K) (a : F) : K :=
  B.equivFun.symm (fun i => a ^ i.val)

theorem weight_no_cancel (B : Basis (Fin ell) F K)
    (x : Fin n → F) (hx : Function.Injective x) (S : Finset (Fin n))
    (hS : S.card ≤ ell) (a : Fin n → F)
    (hz : ∑ j ∈ S, a j • weight B (x j) = 0) :
    ∀ j ∈ S, a j = 0 := by
  classical
  have hcoord (i : Fin ell) : ∑ j ∈ S, a j * x j ^ i.val = 0 := by
    have h := congrArg B.equivFun hz
    rw [map_sum, map_zero] at h
    have h0 := congrFun h i
    simpa only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
      weight, LinearEquiv.apply_symm_apply, Pi.zero_apply] using h0
  let e : Fin S.card ≃ S := (S.equivFinOfCardEq rfl).symm
  let f (i : Fin S.card) := x (e i).val
  let v (i : Fin S.card) := a (e i).val
  have hin : Function.Injective f := fun i j h => e.injective (Subtype.ext (hx h))
  have hv := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hin
    (v := v) (by
      intro i
      have hh := hcoord (Fin.castLE hS i)
      rw [← Finset.sum_attach, ← Finset.univ_eq_attach] at hh
      rw [← Equiv.sum_comp e] at hh
      exact hh)
  intro j hj
  simpa [v] using congrFun hv (e.symm ⟨j,hj⟩)

noncomputable def evalCode (x : Fin n → F) (p : Fin k → K) (j : Fin n) : K :=
  ∑ a : Fin k, p a * (algebraMap F K (x j)) ^ a.val

noncomputable def locator (x : Fin n → F) (T : Finset (Fin n)) : Polynomial F :=
  ∏ j ∈ T, (X - C (x j))

theorem locator_degree (x : Fin n → F) (T : Finset (Fin n)) :
    (locator x T).natDegree = T.card := by
  classical
  rw [locator, Polynomial.natDegree_prod_of_monic]
  · simp
  · intro j _
    exact monic_X_sub_C _

theorem locator_zero_iff (x : Fin n → F) (hx : Function.Injective x)
    (T : Finset (Fin n)) (j : Fin n) :
    (locator x T).eval (x j) = 0 ↔ j ∈ T := by
  classical
  rw [locator, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero, hx.eq_iff]
  exact ⟨fun ⟨a,h,he⟩ => he ▸ h, fun h => ⟨j,h,rfl⟩⟩

theorem evalCode_locator (x : Fin n → F) (T : Finset (Fin n)) (hT : T.card < k)
    (j : Fin n) :
    evalCode x (fun a : Fin k => algebraMap F K ((locator x T).coeff a.val)) j =
        algebraMap F K ((locator x T).eval (x j)) := by
  have hh : (locator x T).natDegree < k := locator_degree x T ▸ hT
  rw [Polynomial.eval_eq_sum_range' hh, map_sum, ← Fin.sum_univ_eq_sum_range]
  simp [evalCode]

#print axioms weight_no_cancel
#print axioms evalCode_locator
end PrescribedRS

namespace PrescribedRS
open Matrix Polynomial
open scoped BigOperators
variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable {k n ell : ℕ}

noncomputable def decodePoly (B : Basis (Fin ell) F K) (x : Fin n → F)
    (S : Fin k → Finset (Fin n)) (c : Fin k → Fin n → F)
    (p : Fin k → K) (i : Fin k) : K :=
  ∑ j ∈ S i, (c i j • weight B (x j)) * evalCode x p j

def agrees (C : (Fin k → K) → Fin n → K) (T : Finset (Fin n))
    (p q : Fin k → K) : Prop := ∀ j ∈ T, C p j = C q j

theorem decodePoly_exact (B : Basis (Fin ell) F K) (x : Fin n → F)
    (hx : Function.Injective x) (S : Fin k → Finset (Fin n))
    (hS : ∀ i, (S i).card ≤ ell) (c : Fin k → Fin n → F)
    (hc : ∀ i j, j ∈ S i → c i j ≠ 0)
    (T : Finset (Fin n)) (hT : T.card < k) (i : Fin k) :
    (∀ p q, agrees (evalCode x) T p q → decodePoly B x S c p i = decodePoly B x S c q i)
       ↔ S i ⊆ T := by
  classical
  constructor
  · contrapose!
    intro hsub
    obtain ⟨j,hj,hjt⟩ := Finset.not_subset.mp hsub
    let p : Fin k → K := fun a => algebraMap F K ((locator x T).coeff a.val)
    refine ⟨p, 0, ?_, ?_⟩
    · intro l hl
      change evalCode x p l = evalCode x 0 l
      rw [show evalCode x p l = algebraMap F K ((locator x T).eval (x l)) from
        evalCode_locator x T hT l, (locator_zero_iff x hx T l).mpr hl]
      simp [evalCode]
    · intro he
      have hsum : ∑ l ∈ S i, (c i l * (locator x T).eval (x l)) • weight B (x l) = 0 := by
        have hh : decodePoly B x S c p i =
            ∑ l ∈ S i, (c i l * (locator x T).eval (x l)) • weight B (x l) := by
          unfold decodePoly
          apply Finset.sum_congr rfl
          intro l _
          rw [evalCode_locator x T hT]
          simp [Algebra.smul_def, mul_assoc, mul_comm, mul_left_comm]
        rw [← hh, he]
        simp [decodePoly, evalCode]
      have hz := weight_no_cancel B x hx (S i) (hS i) _ hsum j hj
      exact ((mul_eq_zero.mp hz).resolve_left (hc i j hj)) |> fun hzero =>
        hjt ((locator_zero_iff x hx T j).mp hzero)
  · intro hsub p q hpq
    unfold decodePoly
    exact Finset.sum_congr rfl (fun j hj => by rw [hpq j (hsub hj)])

theorem evalCode_mds (x : Fin n → F) (hx : Function.Injective x)
    (T : Finset (Fin n)) (hT : k ≤ T.card) (p q : Fin k → K)
    (h : agrees (evalCode x) T p q) : p = q := by
  classical
  have hcard : Fintype.card (Fin k) ≤ Fintype.card T := by simpa using hT
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let y (i : Fin k) : K := algebraMap F K (x (e i).val)
  have hi : Function.Injective y := fun i j hh =>
    e.injective (Subtype.ext (hx ((algebraMap F K).injective hh)))
  have hdiff := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hi
    (v := p-q) (by
      intro j
      have he := h (e j).val (e j).property
      simpa [evalCode, ← Finset.sum_sub_distrib, sub_mul, y, sub_eq_zero] using
        sub_eq_zero.mpr he)
  exact sub_eq_zero.mp hdiff

#print axioms decodePoly_exact
#print axioms evalCode_mds
end PrescribedRS

namespace PrescribedRS
open Matrix
open scoped BigOperators
variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable {k n ell : ℕ}

theorem weight_ne_zero (B : Basis (Fin ell) F K) (a : F) (he : 0 < ell) :
    weight B a ≠ 0 := by
  intro h
  have hh := congrArg B.equivFun h
  have ht := congrFun hh ⟨0,he⟩
  exact one_ne_zero (by simpa only [weight, LinearEquiv.apply_symm_apply, pow_zero,
    map_zero, Pi.zero_apply] using ht)

noncomputable def powRow {k : ℕ} (x : F) (b : Fin k) : K :=
  (algebraMap F K x) ^ b.val

theorem decoder_bijection (B : Basis (Fin ell) F K) (he : 0 < ell)
    (x : Fin n → F) (hx : Function.Injective x) (S : Fin k → Finset (Fin n))
    (v : Fin k → Fin n) (hv : Function.Injective v) (hvS : ∀ i, v i ∈ S i)
    (u w : F) (hu : u ≠ 0) (hw : w ≠ 0) (huw : u ≠ w) :
    ∃ c : Fin k → Fin n → F, (∀ i j, c i j ≠ 0) ∧
      Function.Bijective (fun p => decodePoly B x S c p) := by
  classical
  let z (i : Fin k) := algebraMap F K (x (v i))
  let V := Matrix.vandermonde z
  let A : Matrix (Fin k) (Fin k) K := Matrix.of (fun i =>
    weight B (x (v i)) • V i)
  let D : Matrix (Fin k) (Fin k) K := Matrix.of (fun i =>
    ∑ j ∈ (S i).erase (v i), weight B (x j) • powRow (K := K) (k := k) (x j))
  have hinj : Function.Injective z :=
    (algebraMap F K).injective.comp (hx.comp hv)
  have hV := Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  have hA : A.det ≠ 0 := by
    have heq : A = Matrix.diagonal (fun i => weight B (x (v i))) * V := by
      ext i b
      simp [A, Matrix.diagonal_mul]
    rw [heq, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr (fun i _ => weight_ne_zero B _ he)) hV
  obtain ⟨a,ha,hdet⟩ := pivotRows A D hA u w hu hw huw
  let C : Matrix (Fin k) (Fin k) K :=
    Matrix.of (fun i => algebraMap F K (a i) • A i + D i)
  have hUnit : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_iff_ne_zero.mpr hdet)
  let c (i : Fin k) (j : Fin n) := if j = v i then a i else 1
  refine ⟨c, ?_, ?_⟩
  · intro i j
    by_cases hj : j = v i <;> simp [c, hj, ha i]
  · have heq (p : Fin k → K) : C.mulVec p = decodePoly B x S c p := by
      funext i
      unfold decodePoly
      rw [← Finset.sum_erase_add _ _ (hvS i)]
      have more : ∀ j ∈ (S i).erase (v i), c i j = 1 := by
        intro j hj
        simp [c, (Finset.mem_erase.mp hj).1]
      simp only [Matrix.mulVec, dotProduct, C, A, D, Matrix.of_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.vandermonde_apply, powRow, Finset.sum_apply,
        evalCode, z, c, if_pos rfl, Algebra.smul_def, map_one, one_mul,
        add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      have hpieces :
          (∑ j ∈ (S i).erase (v i), ∑ b : Fin k,
             (algebraMap F K (if j = v i then a i else 1) * weight B (x j)) *
               (p b * (algebraMap F K (x j)) ^ b.val)) =
          ∑ j ∈ (S i).erase (v i), ∑ b : Fin k,
             (weight B (x j) * (algebraMap F K (x j)) ^ b.val) * p b := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [if_neg (Finset.mem_erase.mp hj).1, map_one, one_mul]
        apply Finset.sum_congr rfl
        intro b _
        ring
      rw [hpieces, Finset.sum_comm (s := (S i).erase (v i))]
      rw [add_comm]
      apply congrArg (fun t => _ + t)
      apply Finset.sum_congr rfl
      intro b _
      change ((algebraMap F K (a i)) * (weight B (x (v i)) *
        (algebraMap F K (x (v i))) ^ b.val)) * p b = _
      ring
    exact ⟨(fun p q h => Matrix.mulVec_injective_of_isUnit hUnit (by rwa [heq,heq])),
      fun p => by
        obtain ⟨q,h⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hUnit) p
        exact ⟨q, (heq q).symm.trans h⟩⟩

#print axioms decoder_bijection
end PrescribedRS

namespace PrescribedRS
open scoped BigOperators
variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable {k n ell : ℕ}

def determines (C : (Fin k → K) → Fin n → K) (T : Finset (Fin n)) (i : Fin k) : Prop :=
  ∀ a b, agrees C T a b → a i = b i

noncomputable def decodeLin (B : Basis (Fin ell) F K) (x : Fin n → F)
    (S : Fin k → Finset (Fin n)) (c : Fin k → Fin n → F) :
    (Fin k → K) →ₗ[K] (Fin k → K) where
  toFun := decodePoly B x S c
  map_add' p q := by
    funext i
    simp [decodePoly, evalCode, add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' a p := by
    funext i
    simp only [decodePoly, evalCode, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro b _
    ring

theorem realizes_from_pivots (B : Basis (Fin ell) F K) (he : 0 < ell)
    (x : Fin n → F) (hx : Function.Injective x)
    (S : Fin k → Finset (Fin n)) (hS : ∀ i, (S i).card ≤ ell)
    (v : Fin k → Fin n) (hv : Function.Injective v) (hvS : ∀ i, v i ∈ S i)
    (u w : F) (hu : u ≠ 0) (hw : w ≠ 0) (huw : u ≠ w) :
    ∃ e : (Fin k → K) ≃ₗ[K] (Fin k → K),
      (∀ (T : Finset (Fin n)) (_ : T.card < k) (i : Fin k),
        determines (fun m => evalCode x (e m)) T i ↔ S i ⊆ T) ∧
      (∀ (T : Finset (Fin n)) (_ : k ≤ T.card) (a b : Fin k → K),
        agrees (fun m => evalCode x (e m)) T a b → a = b) := by
  classical
  obtain ⟨c,hc,hbij⟩ := decoder_bijection B he x hx S v hv hvS u w hu hw huw
  let e := LinearEquiv.ofBijective (decodeLin B x S c) hbij
  refine ⟨e.symm, ?_, ?_⟩
  · intro T hT i
    rw [← decodePoly_exact B x hx S hS c (fun i j _ => hc i j) T hT i]
    constructor
    · intro h p q hpq
      have hsrc : agrees (fun m => evalCode x (e.symm m)) T (e p) (e q) := by
        simpa [agrees] using hpq
      exact h (e p) (e q) hsrc
    · intro h a b hab
      have ht := h (e.symm a) (e.symm b) hab
      change e (e.symm a) i = e (e.symm b) i at ht
      simpa using ht
  · intro T hT a b hab
    exact e.symm.injective (evalCode_mds x hx T hT _ _ hab)

#print axioms realizes_from_pivots
end PrescribedRS

namespace PrescribedRS
open scoped BigOperators
variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable {k n ell : ℕ}

theorem realizes_hall (B : Basis (Fin ell) F K) (he : 0 < ell)
    (x : Fin n → F) (hx : Function.Injective x)
    (S : Fin k → Finset (Fin n)) (hS : ∀ i, (S i).card ≤ ell)
    (hHall : ∀ I : Finset (Fin k), I.card ≤ (I.biUnion S).card)
    (u w : F) (hu : u ≠ 0) (hw : w ≠ 0) (huw : u ≠ w) :
    ∃ e : (Fin k → K) ≃ₗ[K] (Fin k → K),
      (∀ (T : Finset (Fin n)) (_ : T.card < k) (i : Fin k),
        determines (fun m => evalCode x (e m)) T i ↔ S i ⊆ T) ∧
      (∀ (T : Finset (Fin n)) (_ : k ≤ T.card) (a b : Fin k → K),
        agrees (fun m => evalCode x (e m)) T a b → a = b) := by
  obtain ⟨v,hv,hvS⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' S).mp hHall
  exact realizes_from_pivots B he x hx S hS v hv hvS u w hu hw huw

#print axioms realizes_hall
end PrescribedRS
