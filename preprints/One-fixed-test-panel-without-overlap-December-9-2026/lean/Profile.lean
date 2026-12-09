import Adaptive
open scoped BigOperators
namespace RiskModulus
noncomputable section
open Classical

variable {I T : Type*} [Fintype I] [Fintype T] [Nonempty T]

def visits {n : ℕ} (p : Plan I n) (w : Path n) (i : I) : ℝ :=
  match p with
  | .done => 0
  | .ask z on => (if z = i then 1 else 0) + visits (on w.1) w.2 i

lemma visits_nonneg {n : ℕ} (p : Plan I n) (w : Path n) (i : I) : 0 ≤ visits p w i := by
  induction p with
  | done => exact le_rfl
  | ask z on ih =>
    unfold visits
    exact add_nonneg (by split <;> norm_num) (ih w.1 w.2)

lemma visits_sum {n : ℕ} (p : Plan I n) (w : Path n) :
    (∑ i, visits p w i) = n := by
  induction p with
  | done => simp [visits]
  | ask z on ih =>
    simp only [visits, Finset.sum_add_distrib]
    rw [ih w.1 w.2, Nat.cast_succ]
    rw [show (∑ i : I, if z = i then (1:ℝ) else 0) = 1 by
      simp [eq_comm (a:=z)], add_comm]

lemma visits_effort {n : ℕ} (p : Plan I n) (w : Path n) (a : I → ℝ) :
    effort a p w = ∑ i, visits p w i * (a i)^2 := by
  induction p with
  | done => simp [effort, visits]
  | ask z on ih =>
    simp only [effort, visits, add_mul, Finset.sum_add_distrib]
    rw [ih w.1 w.2]
    congr 1
    change _ = ∑ i : I, (if z = i then 1 else 0) * (a i)^2
    simp [apply_ite₂, eq_comm (a:=z)]

lemma joint_le {n : ℕ} (u v : T × Path n → ℝ) (h : ∀ w, u w ≤ v w) : joint u ≤ joint v := by
  unfold joint avg jointWeight
  apply Finset.sum_le_sum
  intro w _
  exact mul_le_mul_of_nonneg_left (h w) (mul_nonneg
    (div_nonneg zero_le_one (Nat.cast_nonneg _)) (div_nonneg zero_le_one (pow_nonneg (by norm_num) _)))

lemma joint_const {n : ℕ} (c : ℝ) : joint (fun _ : T × Path n => c) = c := by
  rw [joint_sum]
  simp [mean_sum_const, show (Fintype.card T : ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero]

lemma joint_smul {n : ℕ} (c : ℝ) (v : T × Path n → ℝ) :
    joint (fun w => c * v w) = c * joint v := by
  unfold joint avg
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma joint_sum_out {n : ℕ} (v : I → T × Path n → ℝ) :
    joint (fun w => ∑ i, v i w) = ∑ i, joint (v i) := by
  unfold joint avg
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

def allocation {n : ℕ} (plan : T → Plan I n) (i : I) : ℝ :=
    joint (fun w => visits (plan w.1) w.2 i) / n

lemma allocation_nonneg {n : ℕ} (plan : T → Plan I n) (i : I) :
    0 ≤ allocation plan i := by
  have h := joint_le (fun _ : T × Path n => 0) (fun w => visits (plan w.1) w.2 i)
      (fun w => visits_nonneg (plan w.1) w.2 i)
  rw [joint_const] at h
  exact div_nonneg h (Nat.cast_nonneg _)

lemma allocation_sum {n : ℕ} (plan : T → Plan I n) (hn : n ≠ 0) :
    (∑ i, allocation plan i) = 1 := by
  unfold allocation
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← joint_sum_out]
  simp_rw [visits_sum, joint_const]
  exact mul_inv_cancel₀ (by exact_mod_cast hn)

lemma allocation_effort {n : ℕ} (plan : T → Plan I n) (hn : n ≠ 0) (g : I → ℝ) :
    joint (fun w => effort (fun i => g i / 2) (plan w.1) w.2) =
      n * energy (allocation plan) g / 4 := by
  simp_rw [visits_effort]
  rw [joint_sum_out]
  unfold energy
  rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun w : T × Path n => visits (plan w.1) w.2 i * (g i / 2)^2) =
      (fun w : T × Path n => (g i / 2)^2 * visits (plan w.1) w.2 i) := by funext w; ring
  rw [he,joint_smul]
  unfold allocation
  have hz : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp
  <;> ring

/-- A proposed evaluator's null allocation must cover every bounded shift
that could separate any target's risks by more than twice its tolerance. -/
theorem adaptive_profile_lower {n : ℕ} (plan : T → Plan I n) (hn : n ≠ 0)
    (p : I → ℝ) (ε : ℝ) (g : I → ℝ) (hg : box g)
    (henergy : (n : ℝ) * energy (allocation plan) g < 1/36)
    (hshift : 4*ε < dot p g)
    (riskPlus riskMinus : ℝ)
    (hsep : riskPlus - riskMinus = dot p g / 2)
    (out : T × Path n → ℝ) :
    let GoodPlus (w : T × Path n) : ℝ := if |out w - riskPlus| ≤ ε then 1 else 0
    let GoodMinus (w : T × Path n) : ℝ := if |out w - riskMinus| ≤ ε then 1 else 0
    ¬ (2/3 ≤ joint (fun w => Lr (fun i => g i / 2) (plan w.1) w.2 * GoodPlus w) ∧
       2/3 ≤ joint (fun w => Lr (fun i => -(g i / 2)) (plan w.1) w.2 * GoodMinus w)) := by
  dsimp
  intro hboth
  let k := (riskPlus + riskMinus)/2
  let judge : T × Path n → ℝ := fun w => if k < out w then 1 else 0
  have hbox : box judge := by intro w; unfold judge; split <;> norm_num
  have hsmall : joint (fun w => effort (fun i => g i / 2) (plan w.1) w.2) < 1/144 := by
    rw [allocation_effort plan hn g]
    linarith
  have hmargin : ε < (riskPlus - riskMinus)/2 := by linarith
  have hpos (w : T × Path n) : (if |out w - riskPlus| ≤ ε then (1:ℝ) else 0) ≤ judge w := by
    split
    · rename_i h
      have ht : k < out w := by dsimp [k]; linarith [(abs_le.mp h).1]
      simp [judge, ht]
    · exact (hbox w).1
  have hneg (w : T × Path n) : judge w ≤ 1 - (if |out w - riskMinus| ≤ ε then (1:ℝ) else 0) := by
    split
    · rename_i h
      have ht : ¬ k < out w := by dsimp [k]; linarith [(abs_le.mp h).2]
      simp [judge, ht]
    · simpa using (hbox w).2
  let a := fun i => g i/2
  have ha (i : I) : |a i| ≤ 1/2 := by
    rw [abs_of_nonneg (div_nonneg (hg i).1 (by norm_num))]
    linarith [(hg i).2]
  apply indistinguish_under_budget a plan ha hsmall judge hbox
  constructor
  · exact hboth.1.trans (joint_le _ _ (fun w => mul_le_mul_of_nonneg_left (hpos w) (Lr_pos a (plan w.1) ha w.2).le))
  · have h := joint_le (T:=T) (fun w => Lr (fun i => -a i) (plan w.1) w.2 * judge w)
      (fun w => Lr (fun i => -a i) (plan w.1) w.2 * (1 - (if |out w - riskMinus| ≤ ε then 1 else 0)))
      (fun w => mul_le_mul_of_nonneg_left (hneg w) (Lr_pos _ (plan w.1) (fun i => by simpa using ha i) w.2).le)
    simp only [mul_sub,mul_one, joint_sub, joint_likelihood] at h
    exact h.trans (by linarith [hboth.2])

end
end RiskModulus
