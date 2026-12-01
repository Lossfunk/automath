import PolicyVariation
import Mathlib.Data.Fintype.BigOperators

noncomputable section
open scoped BigOperators
namespace UniformPolicy

variable {I A : Type*} [Fintype A]

def jointDraw (ls : List I) (p : I → A → ℝ)
    (φ : List ((I × A × A) × ℝ) → ℝ) : ℝ :=
  match ls with
  | [] => φ []
  | i::is => ∑ u : A, ∑ v : A, (p i u*p i v) *
      jointDraw is p (fun zs => φ (((i,u,v),1)::zs))

theorem jointDraw_congr (ls : List I) (p : I → A → ℝ)
    (φ ψ : List ((I × A × A) × ℝ) → ℝ)
    (h : ∀ zs, φ zs = ψ zs) : jointDraw ls p φ = jointDraw ls p ψ :=
  congrArg (jointDraw ls p) (funext h)

theorem jointDraw_le (ls : List I) (p : I → A → ℝ) (hp : ∀ i u, 0 ≤ p i u)
    (φ ψ : List ((I × A × A) × ℝ) → ℝ)
    (h : ∀ zs, φ zs ≤ ψ zs) : jointDraw ls p φ ≤ jointDraw ls p ψ := by
  induction ls generalizing φ ψ with
  | nil => exact h _
  | cons i is ih =>
    simp only [jointDraw]
    apply Finset.sum_le_sum
    intro u _
    apply Finset.sum_le_sum
    intro v _
    exact mul_le_mul_of_nonneg_left (ih _ _ (fun zs => h _)) (mul_nonneg (hp i u) (hp i v))

def swapRow (r : (I × A × A) × ℝ) : (I × A × A) × ℝ :=
  ((r.1.1,r.1.2.2,r.1.2.1),r.2)

theorem symSigns (ls : List I) (p : I → A → ℝ)
    (φ : List ((I × A × A) × ℝ) → ℝ)
    (h : ∀ pre post r, φ (pre ++ flipRow r :: post) = φ (pre ++ swapRow r :: post)) :
    jointDraw ls p φ = jointDraw ls p (fun zs => signAvg flipRow zs φ) := by
  induction ls generalizing φ with
  | nil => rfl
  | cons i is ih =>
    have hcons (r : (I × A × A) × ℝ) :
        jointDraw is p (fun zs => φ (r::zs)) =
          jointDraw is p (fun zs => signAvg flipRow zs (fun qs => φ (r::qs))) :=
      ih _ (fun pre post rr => by simpa using h (r::pre) post rr)
    have hneg (u v : A) :
        jointDraw is p (fun zs => signAvg flipRow zs (fun qs =>
          φ (flipRow ((i,u,v),1)::qs))) =
            jointDraw is p (fun zs => signAvg flipRow zs (fun qs => φ (((i,v,u),1)::qs))) := by
      apply jointDraw_congr _ _ _ _
      intro zs
      congr 1
      funext qs
      simpa [swapRow] using h [] qs ((i,u,v),1)
    have hmix (a : List ((I × A × A) × ℝ) → ℝ)
        (b : List ((I × A × A) × ℝ) → ℝ) :
        jointDraw is p (fun z => (a z + b z)/2) =
          (jointDraw is p a + jointDraw is p b)/2 := by
      clear ih hcons hneg h φ i
      induction is generalizing a b with
      | nil => rfl
      | cons i is iu =>
        simp only [jointDraw]
        have h₁ (u v : A) := iu (fun zs => a (((i,u,v),1)::zs)) (fun zs => b (((i,u,v),1)::zs))
        have he (u v : A) : p i u * p i v *
            jointDraw is p (fun zs => (a (((i,u,v),1)::zs) + b (((i,u,v),1)::zs))/2) =
            (p i u*p i v*jointDraw is p (fun zs => a (((i,u,v),1)::zs)) +
              p i u*p i v*jointDraw is p (fun zs => b (((i,u,v),1)::zs)))/2 := by
          rw [h₁]
          ring
        simp only [he]
        simp only [add_div,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib]
    simp only [jointDraw,signAvg,hmix,hneg, ← hcons]
    have ee (u v : A) :
        p i u*p i v * ((jointDraw is p (fun zs => φ (((i,u,v),1)::zs)) +
          jointDraw is p (fun zs => φ (((i,v,u),1)::zs)))/2) =
          (p i u*p i v * jointDraw is p (fun zs => φ (((i,u,v),1)::zs)) +
           p i v*p i u * jointDraw is p (fun zs => φ (((i,v,u),1)::zs)))/2 := by ring
    simp_rw [ee]
    simp only [add_div,div_eq_mul_inv,Finset.sum_add_distrib,← Finset.sum_mul]
    rw [Finset.sum_comm (f:=fun u v => p i v*p i u * jointDraw is p (fun zs => φ (((i,v,u),1)::zs)))]
    ring

variable {M : ℕ}

def diffIncrements (x : I → A → Fin (M+1) → ℝ) (r : I × A × A) (j : Fin (M+1)) : ℝ :=
  x r.1 r.2.1 j - x r.1 r.2.2 j

omit [Fintype A] in
theorem signedSwapping (x : I → A → Fin (M+1) → ℝ) (pre post r) :
    variationPeak (diffIncrements x) (pre ++ flipRow r :: post) =
      variationPeak (diffIncrements x) (pre ++ swapRow r :: post) := by
  unfold variationPeak
  congr 1
  funext t
  congr 1
  simp only [curveValue,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
  congr 2
  simp only [flipRow,swapRow,diffIncrements]
  rw [show (∑ j : Fin (M+1), if j.val≤t then x r.1.1 r.1.2.2 j - x r.1.1 r.1.2.1 j else 0) =
      -(∑ j : Fin (M+1), if j.val≤t then x r.1.1 r.1.2.1 j - x r.1.1 r.1.2.2 j else 0) by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring]
  ring

theorem ghost_grid_free [Fintype I] (ls : List I) (p : I → A → ℝ)
    (hp : ∀ i u, 0 ≤ p i u) (x : I → A → Fin (M+1) → ℝ) :
    jointDraw ls p (variationPeak (diffIncrements x)) ≤
      jointDraw ls p (fun zs =>
        4*(zs.map fun r => (r.2*totalVariation (diffIncrements x r.1))^2).sum) := by
  classical
  rw [symSigns ls p _ (signedSwapping x)]
  exact jointDraw_le ls p hp _ _ (fun zs => grid_free_variation (diffIncrements x) zs)

end UniformPolicy
#print axioms UniformPolicy.ghost_grid_free

