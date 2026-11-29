import PrescribedRS
import Curve

namespace PrescribedRS
open scoped BigOperators
variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable {ell : ℕ}

theorem realized_layout {M V : Type*} [Fintype M] [Fintype V] [DecidableEq V]
    (B : Basis (Fin ell) F K) (he : 0 < ell)
    (x : V → F) (hx : Function.Injective x)
    (S : M → Finset V) (hS : ∀ i, (S i).card ≤ ell)
    (v : M → V) (hv : Function.Injective v) (hvS : ∀ i, v i ∈ S i)
    (u w : F) (hu : u ≠ 0) (hw : w ≠ 0) (huw : u ≠ w) :
    ∃ C : (M → K) →ₗ[K] (V → K),
      (∀ (T : Finset V) (_ : T.card < Fintype.card M) (i : M),
        Unshardable.Determines C T i ↔ S i ⊆ T) ∧
      (∀ (T : Finset V) (_ : Fintype.card M ≤ T.card) (a b : M → K),
        (∀ j ∈ T, C a j = C b j) → a = b) := by
  classical
  let m := Fintype.equivFin M
  let n := Fintype.equivFin V
  let x' := x ∘ n.symm
  let S' (i : Fin (Fintype.card M)) := (S (m.symm i)).map n.toEmbedding
  let v' := n ∘ v ∘ m.symm
  have hS' (i) : (S' i).card ≤ ell := by simpa [S'] using hS (m.symm i)
  have hvS' (i) : v' i ∈ S' i :=
    Finset.mem_map.mpr ⟨_, hvS (m.symm i), rfl⟩
  obtain ⟨e,hSmall,hBig⟩ := realizes_from_pivots B he x' (hx.comp n.symm.injective)
    S' hS' v' (n.injective.comp (hv.comp m.symm.injective)) hvS' u w hu hw huw
  let C : (M → K) →ₗ[K] (V → K) :=
    { toFun := fun a j => evalCode x' (e (fun i => a (m.symm i))) (n j)
      map_add' := by
        intro a b
        have h : (fun i => (a+b) (m.symm i)) =
            (fun i => a (m.symm i))+(fun i => b (m.symm i)) := rfl
        funext j
        change evalCode x' (e (fun i => (a+b) (m.symm i))) (n j) = _
        rw [h, map_add]
        simp only [evalCode, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro s a
        have h : (fun i => (s • a) (m.symm i)) = s • (fun i => a (m.symm i)) := rfl
        funext j
        change evalCode x' (e (fun i => (s • a) (m.symm i))) (n j) = _
        rw [h, map_smul]
        simp only [evalCode, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, RingHom.id_apply] }
  refine ⟨C, ?_, ?_⟩
  · intro T hT i
    let T' := T.map n.toEmbedding
    have hT' : T'.card < Fintype.card M := by simpa [T'] using hT
    have H := hSmall T' hT' (m i)
    have hsub : S' (m i) ⊆ T' ↔ S i ⊆ T := by simp [S', T']
    rw [← hsub, ← H]
    constructor
    · intro H a b hab
      have hp : (fun j => a (m (m.symm j))) = a := by
        funext j
        simp
      have hq : (fun j => b (m (m.symm j))) = b := by
        funext j
        simp
      apply H (fun j => a (m j)) (fun j => b (m j))
      intro j hj
      change evalCode x' (e (fun i => a (m (m.symm i)))) (n j) =
        evalCode x' (e (fun i => b (m (m.symm i)))) (n j)
      rw [hp,hq]
      exact hab (n j) (Finset.mem_map.mpr ⟨j,hj,rfl⟩)
    · intro H a b hab
      have Hp := H (fun j => a (m.symm j)) (fun j => b (m.symm j)) (by
        intro j hj
        obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hj
        exact hab l hl)
      simpa using Hp
  · intro T hT a b hab
    let T' := T.map n.toEmbedding
    have hp := hBig T' (by simpa [T'] using hT)
      (fun j => a (m.symm j)) (fun j => b (m.symm j)) (by
        intro j hj
        obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hj
        exact hab l hl)
    funext i
    simpa using congrFun hp (m i)

#print axioms realized_layout
end PrescribedRS

namespace PrescribedRS
open Unshardable
variable {F K : Type*} [Field F] [Field K] [Fintype K] [Algebra F K]

theorem square_alphabet_curve (k r : ℕ) (hr : 0 < r)
    (B : Basis (Fin 2) F K)
    (x : Block k r → F) (hx : Function.Injective x)
    (u w : F) (hu : u ≠ 0) (hw : w ≠ 0) (huw : u ≠ w) :
    ∃ C : (Input k r → K) →ₗ[K] (Block k r → K),
      LocalityTwo C ∧ MDS C ∧
      ∀ t a : ℕ, 0<t → t<k → 1≤a → a≤r →
        t≤balancedTop (k+r) r a → balancedTop (k+r) r (a-1)<t →
        (∀ T : Finset (Block k r), T.card=t → (determined C T).card+a≤t) ∧
        (∃ T : Finset (Block k r), T.card=t ∧ (determined C T).card+a=t) := by
  classical
  let S (i : Input k r) : Finset (Block k r) := {Sum.inl i.1, Sum.inr i}
  let v (i : Input k r) : Block k r := Sum.inr i
  obtain ⟨C,hsmall,hbig⟩ := realized_layout B (by decide) x hx S
    (by intro i; simp [S,Finset.card_pair]) v Sum.inr_injective
    (by intro i; simp [S,v]) u w hu hw huw
  have hcard := card_input k r hr
  have hout := card_output k r hr
  have hl : LocalityTwo C := by
    intro i
    refine ⟨S i, by simp [S,Finset.card_pair], ?_⟩
    by_cases h : (S i).card < Fintype.card (Input k r)
    · exact (hsmall (S i) h i).mpr (fun _ hh => hh)
    · intro a b hh
      exact congrFun (hbig (S i) (by omega) a b hh) i
  have hm : MDS C := by
    intro T hT i a b hab
    exact congrFun (hbig T hT a b hab) i
  have he (T : Finset (Block k r)) (hT : T.card < k) :
      determined C T = paired k r T := by
    ext i
    rw [mem_determined, hsmall T (by omega)]
    simp [S,paired,Finset.insert_subset_iff,and_comm]
  refine ⟨C,hl,hm,?_⟩
  intro t a htp htk hap har ht hprev
  have hb (T : Finset (Block k r)) (hT : T.card=t) : (determined C T).card+a≤t := by
    rw [he T (by omega)]
    exact paired_curve_bound k r t a hr hap hprev T hT
  refine ⟨hb, ?_⟩
  obtain ⟨T,hT,hgain⟩ := locality_two_survival_witness C Fintype.one_lt_card hl t a hap
    (by rw [hcard,hout]; omega)
    (by rw [hcard,hout,show k+r-k=r by omega]; exact ht)
  exact ⟨T,hT,le_antisymm (hb T hT) hgain⟩

#print axioms square_alphabet_curve
end PrescribedRS

namespace PrescribedRS
open Unshardable

theorem hall_necessary_nonlinear {A M V : Type*} [Fintype A] [Fintype M] [Fintype V]
    [DecidableEq V] (C : (M → A) → V → A)
    (hA : 1 < Fintype.card A) (S : M → Finset V)
    (hS : ∀ i, Determines C (S i) i) (I : Finset M) :
    I.card ≤ (I.biUnion S).card := by
  classical
  apply projection_capacity C _ _ hA
  intro i hi
  apply determines_mono C _ i (hS i)
  intro j hj
  exact Finset.mem_biUnion.mpr ⟨i,hi,hj⟩

#print axioms hall_necessary_nonlinear
end PrescribedRS
