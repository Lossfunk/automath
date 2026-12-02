import ManyMethods
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators

namespace HiddenAtom.Many
open Finset
open scoped BigOperators
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

def copies : ℝ := Fintype.card (Equiv.Perm I)
theorem copies_pos : 0 < copies (I:=I) := by
  have := Fintype.card_pos_iff.mpr (show Nonempty (Equiv.Perm I) from ⟨Equiv.refl I⟩)
  change (0:ℝ) < (Fintype.card (Equiv.Perm I) : ℝ)
  exact_mod_cast this

def sw (w : J → ℝ) (p : J × Equiv.Perm I) : ℝ := w p.1 / copies (I:=I)
def sr (x : J → I → ℝ) (p : J × Equiv.Perm I) (i : I) := x p.1 (p.2 i)
def squares (x : I → ℝ) := ∑ i, x i*x i

theorem invariant_mean (w : J → ℝ) (x : J → I → ℝ) (g : (I → ℝ) → ℝ)
    (inv : ∀ (r : I → ℝ) (π : Equiv.Perm I), g (r ∘ π) = g r) :
    expectation (sw (I:=I) w) (fun p => g (sr x p)) = expectation w (fun j => g (x j)) := by
  unfold expectation
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  have r (π : Equiv.Perm I) : sr x (j,π) = x j ∘ π := rfl
  simp only [sw,r,inv]
  rw [sum_const,card_univ,nsmul_eq_mul]
  have h := copies_pos (I:=I)
  change copies (I:=I) * (w j / copies (I:=I) * g (x j)) = _
  field_simp [h.ne']

theorem symProb (w : J → ℝ) (h : prob w) : prob (sw (I:=I) w) := by
  constructor
  · intro p
    exact div_nonneg (h.1 p.1) (copies_pos (I:=I)).le
  · have eq := invariant_mean w (fun (_ : J) (_ : I) => (0:ℝ)) (fun _ => 1) (fun _ _ => rfl)
    simpa [expectation,h.2] using eq

theorem symDomain (e : ℝ) (x : J→I→ℝ) (dom : ∀ j, domain e (x j)) :
    ∀ p, domain e (sr x p) := by
  intro ⟨j,π⟩
  refine ⟨fun i => (dom j).1 (π i),?_⟩
  rcases (dom j).2 with zero|⟨v,hv⟩
  · exact Or.inl (fun i => zero (π i))
  · exact Or.inr ⟨π.symm v,by simpa [sr] using hv⟩

theorem subtotal_inv (r : I → ℝ) (π : Equiv.Perm I) :
    subtotal (r ∘ π) = subtotal r := Equiv.sum_comp π r

theorem squares_inv (r : I → ℝ) (π : Equiv.Perm I) :
    squares (r ∘ π) = squares r := Equiv.sum_comp π (fun i => r i*r i)

theorem absent_inv (r : I → ℝ) (π : Equiv.Perm I) :
    absent (r ∘ π)=absent r := by
  classical
  have eq : (∀ i, (r ∘ π) i=0) ↔ ∀ i, r i=0 := by
    exact ⟨fun h i => by simpa using h (π.symm i),fun h i => h (π i)⟩
  by_cases h : ∀ i, r i=0
  · rw [absent,if_pos (eq.mpr h),absent,if_pos h]
  · rw [absent,if_neg (fun w => h (eq.mp w)),absent,if_neg h]

def retag (τ : Equiv.Perm I) : Equiv.Perm (Equiv.Perm I) where
  toFun π := τ.trans π
  invFun π := τ.symm.trans π
  left_inv π := by ext i; simp
  right_inv π := by ext i; simp

theorem sym_relabel (w : J → ℝ) (x : J → I → ℝ) (g : (I → ℝ) → ℝ) (τ : Equiv.Perm I) :
    expectation (sw (I:=I) w) (fun p => g (sr x p ∘ τ)) =
      expectation (sw (I:=I) w) (fun p => g (sr x p)) := by
  let eqv : Equiv.Perm (J × Equiv.Perm I) := (Equiv.refl J).prodCongr (retag τ)
  exact Equiv.sum_comp eqv (fun p => sw w p * g (sr x p))

theorem perm_pair (i j k l : I) (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ τ : Equiv.Perm I, τ i=k ∧ τ j=l := by
  let a := Equiv.swap i k
  have ha : a i = k := Equiv.swap_apply_left i k
  have hb : k ≠ a j := ha ▸ a.injective.ne hij
  let b := Equiv.swap (a j) l
  refine ⟨a.trans b,?_ ,?_⟩
  · change b (a i)=k
    rw [ha,Equiv.swap_apply_of_ne_of_ne hb hkl]
  · exact Equiv.swap_apply_left (a j) l

def first (w : J→ℝ) (x : J→I→ℝ) (i : I) :=
  expectation (sw (I:=I) w) (fun p => sr x p i)
def second (w : J→ℝ) (x : J→I→ℝ) (i k : I) :=
  expectation (sw (I:=I) w) (fun p => sr x p i * sr x p k)

theorem first_constant (w : J→ℝ) (x : J→I→ℝ) (i k : I) : first w x i=first w x k := by
  simpa only [Function.comp_apply,Equiv.swap_apply_left] using
    (sym_relabel w x (fun r => r i) (Equiv.swap i k)).symm

theorem second_diag (w : J→ℝ) (x : J→I→ℝ) (i k : I) : second w x i i=second w x k k := by
  simpa only [Function.comp_apply,Equiv.swap_apply_left] using
    (sym_relabel w x (fun r => r i*r i) (Equiv.swap i k)).symm

theorem second_off (w : J→ℝ) (x : J→I→ℝ) (i j k l : I) (hij : i≠j) (hkl : k≠l) :
    second w x i j=second w x k l := by
  obtain ⟨τ,hτ,hτ'⟩ := perm_pair i j k l hij hkl
  simpa only [Function.comp_apply,hτ,hτ'] using
    (sym_relabel w x (fun r => r i*r j) τ).symm

theorem sum_first (w : J→ℝ) (x : J→I→ℝ) :
    (∑ i, first w x i) = expectation w (fun j => subtotal (x j)) := by
  rw [←invariant_mean w x subtotal subtotal_inv]
  unfold first expectation subtotal
  simp only [mul_sum]
  exact sum_comm

theorem sum_diag (w : J→ℝ) (x : J→I→ℝ) :
    (∑ i, second w x i i) = expectation w (fun j => squares (x j)) := by
  rw [←invariant_mean w x squares squares_inv]
  unfold second expectation squares
  simp only [mul_sum]
  exact sum_comm

theorem sum_second (w : J→ℝ) (x : J→I→ℝ) :
    (∑ i, ∑ k, second w x i k) = expectation w (fun j => (subtotal (x j))^2) := by
  rw [←invariant_mean w x (fun r => (subtotal r)^2) (fun r π => congrArg (·^2) (subtotal_inv r π))]
  unfold second expectation subtotal
  calc
    _ = ∑ p : J × Equiv.Perm I, ∑ i, ∑ k, sw w p * (sr x p i * sr x p k) := by
      change (∑ i : I, ∑ k : I, ∑ p : J × Equiv.Perm I,
        sw w p * (sr x p i * sr x p k)) = _
      have inner (i : I) :
          (∑ k : I, ∑ p : J × Equiv.Perm I, sw w p * (sr x p i * sr x p k)) =
            ∑ p : J × Equiv.Perm I, ∑ k : I, sw w p * (sr x p i * sr x p k) := sum_comm
      simp_rw [inner]
      exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro p _
      change _ = sw w p * (∑ i, sr x p i)^2
      rw [pow_two,sum_mul_sum]
      simp only [mul_sum]

theorem symMoments (m n : J→ℝ) (x : J→I→ℝ)
    (h1 : expectation m (fun j => subtotal (x j))=expectation n (fun j => subtotal (x j)))
    (h2 : expectation m (fun j => (subtotal (x j))^2)=expectation n (fun j => (subtotal (x j))^2))
    (hq : expectation m (fun j => squares (x j))=expectation n (fun j => squares (x j))) :
    sameMoments (sw (I:=I) m) (sw (I:=I) n) (sr x) := by
  have hh₁ := (sum_first m x).trans (h1.trans (sum_first n x).symm)
  have hhq := (sum_diag m x).trans (hq.trans (sum_diag n x).symm)
  have hh₂ := (sum_second m x).trans (h2.trans (sum_second n x).symm)
  have constCancel (f g : I → ℝ) (hf : ∀ i j, f i=f j) (hg : ∀ i j, g i=g j)
      (hs : (∑ i, f i)=∑ i, g i) (i : I) : f i=g i := by
    have eq₁ : (∑ j, f j) = ∑ _ : I, f i := sum_congr rfl (fun j _ => hf j i)
    have eq₂ : (∑ j, g j) = ∑ _ : I, g i := sum_congr rfl (fun j _ => hg j i)
    rw [eq₁,eq₂,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at hs
    letI : Nonempty I := ⟨i⟩
    have h : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α:=I)).ne'
    exact mul_left_cancel₀ h hs
  have dg := constCancel (fun i => second m x i i) (fun i => second n x i i)
    (second_diag m x) (second_diag n x) hhq
  constructor
  · exact constCancel _ _ (first_constant m x) (first_constant n x) hh₁
  · intro i k
    by_cases eq : i=k
    · subst k
      exact dg i
    · let P := (univ : Finset (I × I)).filter (fun a => a.1 ≠ a.2)
      have difference : (∑ a : I × I, (second m x a.1 a.2-second n x a.1 a.2))=0 := by
        rw [Fintype.sum_prod_type]
        simp only [sum_sub_distrib,hh₂,sub_self]
      have matchEntry (a : I × I) : second m x a.1 a.2-second n x a.1 a.2 =
          if a.1 ≠ a.2 then second m x i k-second n x i k else 0 := by
        split
        · rename_i hn
          rw [second_off m x _ _ _ _ hn eq,second_off n x _ _ _ _ hn eq]
        · rename_i hn
          have ee := Classical.not_not.mp hn
          rw [ee]
          exact sub_eq_zero.mpr (dg a.2)
      simp_rw [matchEntry] at difference
      rw [←sum_filter,sum_const,nsmul_eq_mul] at difference
      have hP : 0 < P.card := card_pos.mpr ⟨(i,k),mem_filter.mpr ⟨mem_univ _,eq⟩⟩
      have hP' : (P.card : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
      exact sub_eq_zero.mp ((mul_eq_zero.mp difference).resolve_left hP')

#print axioms symMoments
end
end HiddenAtom.Many
