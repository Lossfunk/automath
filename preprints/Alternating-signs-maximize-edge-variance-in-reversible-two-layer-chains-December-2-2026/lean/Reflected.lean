import PathExpectation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
namespace EdgeVariance.Reflected

abbrev State (m : ℕ) := Fin (2*m+1)
variable {m : ℕ}
def adjacent (x y : State m) : Prop :=
  x.val+1=y.val ∨ y.val+1=x.val

instance (x y : State m) : Decidable (adjacent x y) := inferInstanceAs (Decidable (_ ∨ _))

def degree (x : State m) : ℝ := if x.val=0 ∨ x.val=2*m then 1 else 2

noncomputable def P (x y : State m) : ℝ := if adjacent x y then 1/degree x else 0

noncomputable def pi (x : State m) : ℝ := degree x / (4*(m:ℝ))

def increment (x y : State m) : ℝ := (y.val:ℝ)-x.val

def color (x : State m) : Bool := decide (x.val % 2=0)

theorem degree_pos (x : State m) : 0<degree x := by unfold degree; split <;> norm_num

theorem adj_symm (x y : State m) : adjacent x y ↔ adjacent y x := by
  simp only [adjacent,or_comm]

theorem P_nonneg (x y : State m) : 0 ≤ P x y := by
  unfold P
  split
  · exact div_nonneg zero_le_one (degree_pos x).le
  · exact le_rfl

theorem pi_nonneg (x : State m) : 0 ≤ pi x := by
  apply div_nonneg (degree_pos x).le
  positivity

theorem balanced : balance (pi (m:=m)) P := by
  intro x y
  by_cases h : adjacent x y
  · rw [P,P,if_pos h,if_pos ((adj_symm x y).mp h)]
    unfold pi
    have hx := (degree_pos x).ne'
    have hy := (degree_pos y).ne'
    by_cases hm : (m:ℝ)=0
    · simp [hm]
    · field_simp [hm,hx,hy] <;> ring
  · rw [P,P,if_neg h,if_neg (mt (adj_symm x y).mpr h),mul_zero,mul_zero]

theorem increments_anti (x y : State m) : increment x y = -increment y x := by
  unfold increment; ring

theorem inc_up {x y : State m} (h : x.val+1=y.val) : increment x y = 1 := by
  unfold increment
  exact_mod_cast (show (y.val:ℤ)-x.val=1 by omega)
theorem inc_down {x y : State m} (h : y.val+1=x.val) : increment x y = -1 := by
  unfold increment
  exact_mod_cast (show (y.val:ℤ)-x.val= -1 by omega)

theorem switches_color : switches (P (m:=m)) color := by
  intro x y h
  apply if_neg
  intro ha
  have he : (x.val%2=0) ↔ (y.val%2=0) := by
    unfold color at h
    constructor
    · intro hx; exact of_decide_eq_true (h ▸ decide_eq_true hx)
    · intro hy; exact of_decide_eq_true (h.symm ▸ decide_eq_true hy)
  rcases ha with h|h <;> omega

theorem sum_adj (x : State m) (f : State m → ℝ) :
    (∑ y, if adjacent x y then f y else 0) =
      (if h : x.val < 2*m then f ⟨x.val+1,by omega⟩ else 0) +
      (if h : x.val > 0 then f ⟨x.val-1,by omega⟩ else 0) := by
  classical
  have he (y : State m) : (if adjacent x y then f y else 0) =
      (if x.val+1=y.val then f y else 0) +
      (if y.val+1=x.val then f y else 0) := by
    unfold adjacent
    by_cases h₁ : x.val+1=y.val
    · have h₂ : ¬ y.val+1=x.val := by omega
      simp [h₁,h₂]
    · by_cases h₂ : y.val+1=x.val <;> simp [h₁,h₂]
  simp only [he,Finset.sum_add_distrib]
  congr 1
  · by_cases h : x.val < 2*m
    · let y : State m := ⟨x.val+1,by omega⟩
      rw [dif_pos h,Finset.sum_eq_single y]
      · exact if_pos rfl
      · intro z _ hz
        exact if_neg (fun he => hz (Fin.ext he.symm))
      · simp
    · rw [dif_neg h]
      apply Finset.sum_eq_zero
      intro y _
      exact if_neg (by have hh := y.isLt; omega)
  · by_cases h : x.val>0
    · let y : State m := ⟨x.val-1,by omega⟩
      rw [dif_pos h,Finset.sum_eq_single y]
      · exact if_pos (by change (x.val-1)+1=x.val; omega)
      · intro z _ hz
        exact if_neg (fun he => hz (Fin.ext (by change z.val=x.val-1; omega)))
      · simp
    · rw [dif_neg h]
      apply Finset.sum_eq_zero
      intro y _
      exact if_neg (by omega)

theorem row_sum (hm : 0<m) (x : State m) : (∑ y, P x y)=1 := by
  unfold P
  rw [sum_adj]
  have hh := x.isLt
  unfold degree
  by_cases h : x.val=0
  · simp [h,show 0<2*m by omega]
  · by_cases h' : x.val=2*m
    · simp [h,h',hm,show 0<2*m by omega]
    · simp [h,h',show 0<x.val by omega,show x.val<2*m by omega]
      norm_num

theorem kernel (hm : 0<m) : isKernel (P (m:=m)) :=
  ⟨P_nonneg,row_sum hm⟩

theorem drift_interior (x : State m) (h₀ : 0<x.val) (h₁ : x.val<2*m) :
    drift P increment x = 0 := by
  unfold drift P
  conv_lhs =>
    enter [2,y]
    rw [show (if adjacent x y then 1 / degree x else 0) * increment x y =
      if adjacent x y then (1 / degree x)* increment x y else 0 by split <;> simp]
  rw [sum_adj,dif_pos h₀,dif_pos h₁]
  have hu : increment x (⟨x.val+1,by omega⟩ : State m) = 1 := inc_up rfl
  have hd : increment x (⟨x.val-1,by omega⟩ : State m) = -1 :=
    inc_down (by change x.val-1+1=x.val; omega)
  rw [hu,hd]
  ring

theorem drift_odd (x : State m) (hx : color x = false) : drift P increment x = 0 := by
  have ho : ¬ x.val%2 = 0 := by simpa [color] using hx
  have h := x.isLt
  exact drift_interior x (by omega) (by omega)

theorem pi_sum (hm : 0<m) : (∑ x : State m, pi x)=1 := by
  classical
  have de (x : State m) : degree x = 2-(if x.val=0 then 1 else 0)-
      (if x.val=2*m then 1 else 0) := by
    unfold degree
    by_cases h : x.val=0
    · simp [h,show m≠0 by omega] <;> norm_num
    · by_cases h' : x.val=2*m <;> simp [h,h',show m≠0 by omega] <;> norm_num
  have mass (a : State m) : (∑ x : State m, if x.val=a.val then (1:ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      exact if_neg (fun he => hb (Fin.ext he))
    · simp
  unfold pi
  rw [← Finset.sum_div]
  simp only [de,Finset.sum_sub_distrib]
  rw [mass (⟨0,by omega⟩ : State m),mass (⟨2*m,by omega⟩ : State m)]
  simp [Fintype.card_fin]
  have hp : (m:ℝ)>0 := by exact_mod_cast hm
  field_simp
  <;> ring

theorem unit_diag (hm : 0<m) : oneStepSecond (pi (m:=m)) P increment = 1 := by
  unfold oneStepSecond
  have f (x y : State m) : pi x * P x y * increment x y ^ 2 = pi x * P x y := by
    by_cases h : adjacent x y
    · rcases h with h|h
      · rw [inc_up h]; ring
      · rw [inc_down h]; ring
    · simp [P,h]
  simp only [f,← Finset.mul_sum,row_sum hm,mul_one]
  exact pi_sum hm

theorem worst_stationary_reflection (hm : 0<m) (n : ℕ) (w : ℕ → ℝ) (hw : ∀ i, |w i|≤1) :
    actualVariance (pi (m:=m)) P increment n w ≤ actualVariance (pi (m:=m)) P increment n (alternating 1) ∧
    actualVariance (pi (m:=m)) P increment n (alternating 1) =
      2*(n:ℝ)-actualVariance (pi (m:=m)) P increment n (fun _ => 1) := by
  have h := exact_worst_variance (pi (m:=m)) P increment balanced increments_anti
    pi_nonneg (kernel hm) color switches_color false drift_odd n w hw
  rwa [unit_diag hm,mul_one] at h

end EdgeVariance.Reflected
#print axioms EdgeVariance.Reflected.worst_stationary_reflection
