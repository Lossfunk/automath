import InputTree
import Mathlib.Algebra.BigOperators.Field

open scoped BigOperators
namespace ObliviousChores

structure Policy (s : ℕ) where
  first : List (Draw s) → Draw s
  last : List (Draw s) → Draw s → Agent s
  valid : ∀ h d, last h d∈eligible d

noncomputable def localPass {s : ℕ} (α : ℝ) (p : Policy s) (h : List (Draw s)) (d : Draw s) : Bool := by
  classical
  exact decide (Pass α d (p.first h) (p.last h d))

theorem blocked {s : ℕ} (hs : 0<s) (α : ℝ) (hα : 0≤α) (hlt : 2*α<(s:ℝ))
    (p : Policy s) (h : List (Draw s)) : ∃ d, localPass α p h d=false := by
  classical
  refine ⟨p.first h,?_⟩
  unfold localPass
  exact decide_eq_false (fail_at_own_draw hs α hα hlt _ _ (p.valid h _))

theorem card_draw (s : ℕ) : Fintype.card (Draw s) = (s*s)^s := by
  simp [Draw,Agent,Fintype.card_fun]

noncomputable def robustSuccess {E : Type*} [Fintype E] {s n : ℕ}
    (α : ℝ) (weights : E → ℝ) (pol : E → Policy s) (a : Input (Draw s) n) : ℝ :=
  ∑ e, weights e * (if passes (localPass α (pol e)) n [] a then 1 else 0)

theorem hard_fixed_input {E : Type*} [Fintype E] {s : ℕ}
    (hs : 0<s) (α : ℝ) (ha : 0≤α) (hb : 2*α<(s:ℝ))
    (n : ℕ) (weights : E → ℝ) (hw : ∀ e, 0≤weights e) (ht : ∑ e, weights e=1)
    (pol : E → Policy s) :
    ∃ a : Input (Draw s) n,
      robustSuccess α weights pol a ≤ (((Fintype.card (Draw s):ℝ)-1)/(Fintype.card (Draw s):ℝ))^n := by
  classical
  let D := Draw s
  let N := Fintype.card D
  have hN : 0 < N := by change 0 < Fintype.card (Draw s); rw [card_draw]; exact pow_pos (Nat.mul_pos hs hs) _
  have hR : (0:ℝ) < N := by exact_mod_cast hN
  have hpos : 0 < (N:ℝ)^n := pow_pos hR _
  have hsum : (∑ a : Input D n, robustSuccess α weights pol a) ≤ ((N:ℝ)-1)^n := by
    unfold robustSuccess
    rw [Finset.sum_comm]
    conv_lhs =>
      enter [2,e]
      rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ e, weights e * ((N:ℝ)-1)^n := by
        apply Finset.sum_le_sum
        intro e _
        apply mul_le_mul_of_nonneg_left _ (hw e)
        have h := success_frac_bound (localPass α (pol e)) (blocked hs α ha hb (pol e)) n []
        unfold success at h
        push_cast at h
        exact h
      _ = _ := by rw [← Finset.sum_mul,ht,one_mul]
  let c : ℝ := (((N:ℝ)-1)/(N:ℝ))^n
  change ∃ a : Input D n, robustSuccess α weights pol a ≤ c
  by_cases hn : ∃ a : Input D n, robustSuccess α weights pol a ≤ c
  · exact hn
  exfalso
  push_neg at hn
  have hcard : Fintype.card (Input D n)>0 := by rw [cardInput]; exact pow_pos hN _
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp hcard
  have hh : (∑ a : Input D n, c) < ∑ a : Input D n, robustSuccess α weights pol a := by
    apply Finset.sum_lt_sum (fun u _ => (hn u).le)
    exact ⟨a,Finset.mem_univ _,hn a⟩
  have eq : (∑ a : Input D n, c) = ((N:ℝ)-1)^n := by
    simp only [Finset.sum_const,Finset.card_univ,cardInput,Nat.cast_pow,nsmul_eq_mul,c,div_pow]
    field_simp
    exact mul_comm _ _
  exact (not_lt_of_ge hsum) (eq ▸ hh)

end ObliviousChores
#print axioms ObliviousChores.hard_fixed_input
