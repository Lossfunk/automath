import PolicyHinges
import PolicyTail
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
open scoped BigOperators
namespace UniformPolicy

def gridIncrements {M : ℕ} (f : Fin (M+1) → ℝ) (j : Fin (M+1)) : ℝ :=
  if hj : 0 < j.val then f j-f ⟨j.val-1,by omega⟩ else f j

theorem grid_prefix {M : ℕ} (f : Fin (M+1)→ℝ) (k : Fin (M+1)) :
    (∑ j : Fin (M+1), if j.val ≤ k.val then gridIncrements f j else 0) = f k := by
  let eq (t : ℕ) (h : t<M+1) := (∑ j : Fin (M+1), if j.val ≤ t then gridIncrements f j else 0) = f ⟨t,h⟩
  have aux (t : ℕ) (h : t<M+1) : eq t h := by
    induction t with
    | zero =>
      dsimp [eq]
      have hpoint (j : Fin (M+1)) : (if j.val≤0 then gridIncrements f j else 0) =
          if j=0 then gridIncrements f 0 else 0 := by
        by_cases hj : j=0
        · simp [hj]
        · have hne : j.val ≠ 0 := by intro he; exact hj (Fin.ext he)
          simp [hj,hne]
      simp_rw [hpoint]
      simp [gridIncrements]
    | succ t ih =>
      let j₀ : Fin (M+1) := ⟨t+1,h⟩
      have hx (j : Fin (M+1)) : (if j.val≤t+1 then gridIncrements f j else 0) =
          (if j.val≤t then gridIncrements f j else 0) +
             (if j=j₀ then gridIncrements f j₀ else 0) := by
        by_cases he : j=j₀
        · subst j
          simp [j₀]
        · have hv : j.val≠t+1 := fun e => he (Fin.ext e)
          have hiff : j.val≤t+1 ↔ j.val≤t := by omega
          simp [he,hiff]
      simp only [eq,Nat.succ_eq_add_one]
      simp_rw [hx,Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ j₀)]
      rw [show (∑ j : Fin (M+1), if j.val ≤ t then gridIncrements f j else 0) =
        f ⟨t,by omega⟩ from ih (by omega)]
      simp only [gridIncrements,j₀,Nat.zero_lt_succ,dif_pos,Nat.add_sub_cancel]
      ring
  exact aux k.val k.isLt

theorem grid_variation_split {M : ℕ} (f : Fin (M+1)→ℝ) :
    totalVariation (gridIncrements f) = |f 0| +
      ∑ j : Fin M, |f j.succ-f j.castSucc| := by
  rw [totalVariation,Fin.sum_univ_succ]
  simp only [gridIncrements,Fin.val_zero,lt_self_iff_false,dif_neg, Fin.val_succ, Nat.zero_lt_succ,dif_pos,Nat.add_sub_cancel]
  rfl

theorem travel_grid {M : ℕ} (f : ℝ→ℝ) (g : Fin (M+1) → ℝ) (b : ℝ) :
    travel f (g 0) (List.ofFn (fun j : Fin M => g j.succ)) b =
      (∑ j : Fin M,|f (g j.succ)-f (g j.castSucc)|) + |f b-f (g (Fin.last M))| := by
  induction M with
  | zero => simp [travel,Fin.last]
  | succ M ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ,travel]
    rw [ih (fun j => g j.succ)]
    have hcast (j : Fin M) : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
    simp only [Fin.succ_zero_eq_one,Fin.castSucc_zero,hcast,Fin.succ_last]
    ring

theorem grid_variation_travel {M : ℕ} (f : ℝ→ℝ) (g : Fin (M+1)→ℝ) (a b : ℝ)
    (hm : Monotone g) (hg : ∀ j,a≤g j ∧ g j≤b) :
    totalVariation (gridIncrements (fun j => f (g j))) ≤
      |f a| + travel f a (List.ofFn g) b := by
  rw [grid_variation_split,List.ofFn_succ,travel,travel_grid]
  have ht := abs_add_le (f a) (f (g 0)-f a)
  have he : f a+(f (g 0)-f a) = f (g 0) := by ring
  rw [he] at ht
  linarith only [ht,abs_nonneg (f b-f (g (Fin.last M)))]

theorem correction_grid_variation {M : ℕ} (g : Fin (M+1)→ℝ) (hmon : Monotone g)
    (hg : ∀ j,0≤g j ∧ g j≤1) (origin Δ x₀ x₁ y₀ y₁ : ℝ) :
    totalVariation (gridIncrements (fun j => correction origin Δ (mix (g j) x₀ x₁)
      (mix (g j) y₀ y₁))) ≤ 41*(max |(x₀-y₀)/Δ| |(x₁-y₁)/Δ|)^2 := by
  let f := fun t => correction origin Δ (mix t x₀ x₁) (mix t y₀ y₁)
  let H := (max |(x₀-y₀)/Δ| |(x₁-y₁)/Δ|)^2
  have h := grid_variation_travel f g 0 1 hmon hg
  have hpath : InPath 0 1 (List.ofFn g) := by
    refine ⟨?_,List.pairwise_ofFn.mpr (fun i j hlt => hmon hlt.le)⟩
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact hg j
  have ht : travel f 0 (List.ofFn g) 1 ≤ 40*H := correction_travel origin Δ x₀ x₁ y₀ y₁ _ hpath
  have h0 : |f 0|≤H := correction_affine_envelope origin Δ 0 x₀ x₁ y₀ y₁ le_rfl zero_le_one
  change totalVariation (gridIncrements (fun j => f (g j))) ≤ 41*H
  exact h.trans (by linarith only [ht,h0])

theorem squared_correction_grid_variation {M : ℕ} (g : Fin (M+1)→ℝ) (hmon : Monotone g)
    (hg : ∀ j,0≤g j ∧ g j≤1) (origin Δ x₀ x₁ y₀ y₁ : ℝ) :
    (totalVariation (gridIncrements (fun j => correction origin Δ (mix (g j) x₀ x₁)
      (mix (g j) y₀ y₁))))^2 ≤ 1681*(((x₀-y₀)/Δ)^4+((x₁-y₁)/Δ)^4) := by
  have h := pow_le_pow_left₀ (totalVariation_nonneg _) 
    (correction_grid_variation g hmon hg origin Δ x₀ x₁ y₀ y₁) 2
  apply h.trans
  let x := (x₀-y₀)/Δ
  let y := (x₁-y₁)/Δ
  change (41*(max |x| |y|)^2)^2 ≤ 1681*(x^4+y^4)
  rcases le_total |x| |y| with hle | hle
  · rw [max_eq_right hle]
    simp only [mul_pow, sq_abs, ← pow_mul, show (2:ℕ)*2=4 by decide]
    nlinarith only [show 0≤x^4 by positivity]
  · rw [max_eq_left hle]
    simp only [mul_pow, sq_abs, ← pow_mul, show (2:ℕ)*2=4 by decide]
    nlinarith only [show 0≤y^4 by positivity]

end UniformPolicy
#print axioms UniformPolicy.grid_prefix
#print axioms UniformPolicy.squared_correction_grid_variation
