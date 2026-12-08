import Seed

open scoped BigOperators
open Matrix
namespace CommProbe
variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I]

theorem column_in_image (K : Matrix I I F) (i : I) : K.col i ∈ image K := by
  rw [image, Matrix.range_mulVecLin]
  exact Submodule.subset_span (Set.mem_range_self i)

theorem image_transpose_skew (K : Matrix I I F) (h : Kᵀ = -K) :
    image Kᵀ = image K := by
  rw [h]
  ext y
  constructor <;> rintro ⟨x, hx⟩ <;> refine ⟨-x, ?_⟩
  · change K *ᵥ (-x) = y
    simpa [Matrix.mulVec_neg, Matrix.neg_mulVec] using hx
  · change (-K) *ᵥ (-x) = y
    simpa [Matrix.mulVec_neg, Matrix.neg_mulVec] using hx

theorem exists_echelon_factor (K : Matrix I I F) (hK : Kᵀ = -K) (c : I → ℕ)
    (hc : Function.Injective c) (N : ℕ) (hN : ∀ i, c i < N) :
    ∃ (a : ℕ) (E : Matrix (Fin a) I F) (L : Matrix I (Fin a) F) (p : Fin a → I),
      a = Module.finrank F (image K) ∧ K = L * E ∧ Function.Injective p ∧
      (∀ i, E i (p i) ≠ 0) ∧ (∀ i j, c j < c (p i) → E i j = 0) := by
  classical
  let W := image K
  let J := {i // IsPivot W c i}
  let a := Fintype.card J
  let e : Fin a ≃ J := (Fintype.equivFin J).symm
  let p : Fin a → I := fun i => (e i).val
  let E : Matrix (Fin a) I F := Matrix.of fun i => pivotRow W c (e i)
  have hSpan : Submodule.span F (Set.range (fun i => E i)) = W := by
    rw [← pivot_span W c hc N hN]
    congr 1
    apply Set.ext
    intro v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, by change pivotRow W c (e (e.symm i)) = _; rw [e.apply_symm_apply]⟩
  have hf : a = Module.finrank F W := by
    rw [← pivot_span W c hc N hN, finrank_span_eq_card (pivot_independent W c hc)]
  have hr (i : I) : ∃ b : Fin a → F, (∑ k, b k • (fun j => E k j)) = K i := by
    apply (Submodule.mem_span_range_iff_exists_fun F).mp
    rw [hSpan]
    change K i ∈ image K
    rw [← image_transpose_skew K hK]
    exact column_in_image Kᵀ i
  choose b hb using hr
  let L : Matrix I (Fin a) F := Matrix.of b
  refine ⟨a, E, L, p, hf, ?_, fun i j h => e.injective (Subtype.ext h),
    fun i => (pivot_spec W c (e i)).2.1, fun i j h => (pivot_spec W c (e i)).2.2 j h⟩
  ext i j
  simpa [Matrix.mul_apply, L] using (congrFun (hb i) j).symm

def takePrefix {a m : ℕ} (h : a ≤ m) : Matrix (Fin m) (Fin a) F :=
  Matrix.of fun i j => if i = Fin.castLE h j then 1 else 0

theorem trajectory_prefix (c : I → ℕ) (s : I → F) {a m : ℕ} (h : a ≤ m) (t : F) :
    trajectory c s m t * takePrefix h = trajectory c s a t := by
  ext i b
  simp only [Matrix.mul_apply, takePrefix, Matrix.of_apply, trajectory, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq']

def Spans (K : Matrix I I F) {m : ℕ} (X : Matrix I (Fin m) F) : Prop :=
  ∃ U : Matrix (Fin m) I F, K * X * U = K

theorem bad_trajectory_count (K : Matrix I I F) (hK : Kᵀ = -K)
    (c : I → ℕ) (hc : Function.Injective c) (s : I → F) (hs : Function.Injective s)
    (m d : ℕ) (hd : ∀ i, c i ≤ d) (hm : Module.finrank F (image K) ≤ m)
    (T : Finset F) : by classical exact
    (T.filter (fun t => ¬ Spans K (trajectory c s m t))).card ≤ m*d := by
  classical
  obtain ⟨a, E, L, p, ha, hK', hp, hdiag, hz⟩ :=
    exists_echelon_factor K hK c hc (d+1) (fun i => Nat.lt_succ_of_le (hd i))
  have ham : a ≤ m := ha ▸ hm
  refine (Finset.card_le_card (t := T.filter
      (fun t => (E * trajectory c s a t).det = 0)) ?_).trans ?_
  · intro t ht
    obtain ⟨htT, hbad⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨htT, ?_⟩
    by_contra hdet
    apply hbad
    let X := trajectory c s m t
    let P := takePrefix (F := F) ham
    let M := E * trajectory c s a t
    have hXP : X * P = trajectory c s a t := trajectory_prefix c s ham t
    have hInv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)
    refine ⟨P * (M⁻¹ * E), ?_⟩
    change K * X * (P * (M⁻¹ * E)) = K
    calc
      _ = (L * (E * (X * P))) * (M⁻¹ * E) := by rw [hK']; simp [Matrix.mul_assoc]
      _ = K := by rw [hXP, ← show M = E * trajectory c s a t from rfl, hK'];
                   rw [Matrix.mul_assoc L M, ← Matrix.mul_assoc M M⁻¹ E, hInv, Matrix.one_mul]
  · exact (block_bad_seeds E c hc s hs p hp hdiag hz d hd T).trans
      (Nat.mul_le_mul_right d ham)

end CommProbe
