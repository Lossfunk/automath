import FiniteConeComparison
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace KneserIntegral.MatrixPeeling
open scoped BigOperators
open SquareZero
variable {J : Type*} [Fintype J]
variable (D : Complex ℤ (J → ℤ))
variable (A : Matrix J J ℤ)
variable (entry : ∀ (x : J → ℤ) a, D.d x a = ∑ b : J, A a b * x b)
variable (height : J → ℕ)
variable (upper : ∀ a b, height b < height a → A a b = 0)

abbrev Layer (n : ℕ) := {a : J // height a = n}
noncomputable instance (n : ℕ) : Fintype (Layer height n) := Fintype.ofFinite _
def layerMatrix (n : ℕ) : Matrix (Layer height n) (Layer height n) ℤ :=
  fun a b => A a.val b.val

def filtration (n : ℕ) : Submodule ℤ (J → ℤ) where
  carrier := {x | ∀ a, n ≤ height a → x a = 0}
  zero_mem' := by simp
  add_mem' hx hy := by intro a h; simp [hx a h,hy a h]
  smul_mem' r x hx := by intro a h; simp [hx a h]

theorem filtration_zero : filtration height 0 = ⊥ := by
  ext x
  change (∀ a, 0 ≤ height a → x a = 0) ↔ x ∈ (⊥ : Submodule ℤ (J → ℤ))
  simp [funext_iff]
theorem filtration_top (N : ℕ) (hN : ∀ a, height a < N) : filtration height N = ⊤ := by
  ext x
  change (∀ a, N ≤ height a → x a = 0) ↔ x ∈ (⊤ : Submodule ℤ (J → ℤ))
  simp [show ∀ a, ¬ N ≤ height a from fun a => Nat.not_le.mpr (hN a)]

include entry upper in
theorem d_in_filtration (n : ℕ) (x : J → ℤ) (hx : x ∈ filtration height n) :
    D.d x ∈ filtration height n := by
  intro a ha
  rw [entry]
  apply Finset.sum_eq_zero
  intro b _
  by_cases hb : n ≤ height b
  · simp [hx b hb]
  · simp [upper a b (by omega)]

def layerRestrict (n : ℕ) (x : J → ℤ) : Layer height n → ℤ := fun a => x a.val
def layerExtend (n : ℕ) (x : Layer height n → ℤ) (a : J) : ℤ :=
  if h : height a = n then x ⟨a,h⟩ else 0
theorem layerRestrict_extend (n : ℕ) (x : Layer height n → ℤ) :
    layerRestrict height n (layerExtend height n x) = x := by
  funext a
  simp [layerExtend,layerRestrict,a.property]
theorem layerExtend_in_filtration (n : ℕ) (x : Layer height n → ℤ) :
    layerExtend height n x ∈ filtration height (n+1) := by
  intro a ha
  exact dif_neg (by omega)

include entry upper in
theorem layer_d (n : ℕ) (x : J → ℤ) (hx : x ∈ filtration height (n+1)) :
    layerRestrict height n (D.d x) =
      (layerMatrix A height n).mulVecLin (layerRestrict height n x) := by
  classical
  funext a
  change D.d x a.val = ∑ b : Layer height n, A a.val b.val * x b.val
  rw [entry]
  let e : Layer height n ↪ J := ⟨Subtype.val,Subtype.val_injective⟩
  have he : (Finset.univ : Finset (Layer height n)).map e =
      Finset.univ.filter (fun b : J => height b = n) := by
    ext b
    constructor
    · intro h
      obtain ⟨c,_,rfl⟩ := Finset.mem_map.mp h
      simp [e,c.property]
    · intro h
      exact Finset.mem_map.mpr ⟨⟨b,(Finset.mem_filter.mp h).2⟩,Finset.mem_univ _,rfl⟩
  calc
    _ = ∑ b ∈ Finset.univ.filter (fun b : J => height b = n), A a.val b * x b := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : height b = n
      · simp [hb]
      · rw [if_neg hb]
        rcases lt_or_gt_of_ne hb with h|h
        · rw [upper _ _ (by simpa only [a.property] using h),zero_mul]
        · rw [hx b (by omega),mul_zero]
    _ = _ := by rw [← he,Finset.sum_map]; rfl

include entry upper in
theorem acyclic_of_layers (N : ℕ) (hN : ∀ a, height a < N)
    (exact_layer : ∀ n<N, ∀ x : Layer height n → ℤ,
      (layerMatrix A height n).mulVecLin x = 0 →
      ∃ b, (layerMatrix A height n).mulVecLin b = x) : D.Acyclic := by
  apply D.acyclic_of_peeling (filtration height) N (filtration_zero height) (filtration_top height N hN)
  intro n hn x hx cx
  have hl := layer_d D A entry height upper n x hx
  obtain ⟨b,hb⟩ := exact_layer n hn (layerRestrict height n x) (by
    rw [← hl,cx]
    rfl)
  let y := layerExtend height n b
  have hy := layerExtend_in_filtration height n b
  have hd := d_in_filtration D A entry height upper (n+1) y hy
  have e : layerRestrict height n (D.d y) = layerRestrict height n x := by
    rw [layer_d D A entry height upper n y hy,show layerRestrict height n y = b from
      layerRestrict_extend height n b,hb]
  refine ⟨y,?_⟩
  intro a ha
  change x a - D.d y a = 0
  by_cases he : height a = n
  · have h := congrFun e ⟨a,he⟩
    exact sub_eq_zero.mpr h.symm
  · rw [hx a (by omega),hd a (by omega),sub_zero]

end KneserIntegral.MatrixPeeling
#print axioms KneserIntegral.MatrixPeeling.acyclic_of_layers
