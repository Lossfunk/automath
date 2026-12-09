import Tree
open scoped BigOperators

namespace RiskModulus
noncomputable section
variable {I T : Type*} [Fintype T] [Nonempty T]

def jointWeight (T : Type*) [Fintype T] (n : ℕ) : T × Path n → ℝ :=
  fun _ => (1/(Fintype.card T : ℝ)) * (1/(2:ℝ)^n)

def joint {n : ℕ} (f : T × Path n → ℝ) : ℝ := avg (jointWeight T n) f

lemma joint_sum {n : ℕ} (f : T × Path n → ℝ) :
    joint f = (∑ t : T, mean (fun w => f (t,w))) / Fintype.card T := by
  unfold joint avg mean jointWeight
  rw [Fintype.sum_prod_type]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro w _
  ring

lemma joint_one {n : ℕ} : joint (fun _ : T × Path n => (1:ℝ)) = 1 := by
  rw [joint_sum]
  simp [mean_sum_const, show (Fintype.card T : ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero]

lemma joint_sub {n : ℕ} (f g : T × Path n → ℝ) :
    joint (fun w => f w - g w) = joint f - joint g := by
  unfold joint avg
  simp only [mul_sub, Finset.sum_sub_distrib]

lemma joint_likelihood {n : ℕ} (a : I → ℝ) (p : T → Plan I n) :
    joint (fun h => Lr a (p h.1) h.2) = 1 := by
  rw [joint_sum]
  simp [Lr_mean, show (Fintype.card T : ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero]

lemma joint_entropy {n : ℕ} (a : I → ℝ) (p : T → Plan I n)
    (ha : ∀ z, |a z| ≤ 1/2) :
    joint (fun h => -Real.log (Lr a (p h.1) h.2)) ≤
    joint (fun h => effort a (p h.1) h.2) := by
  rw [joint_sum,joint_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun t _ => entropy_effort a (p t) ha)) (Nat.cast_nonneg _)

lemma effort_neg {n : ℕ} (a : I → ℝ) (p : Plan I n) (w : Path n) :
    effort (fun z => -a z) p w = effort a p w := by
  induction p with
  | done => rfl
  | ask z on ih =>
    change (-a z)^2 + effort (fun z => -a z) (on w.1) w.2 =
      (a z)^2 + effort a (on w.1) w.2
    rw [ih w.1 w.2]
    ring

/-- Tradeoff for any adaptive design, with no allocation or likelihood-ratio
assumption on the null's query frequencies across the item domain. -/
theorem indistinguish_under_budget {n : ℕ} (a : I → ℝ) (p : T → Plan I n)
    (ha : ∀ z, |a z| ≤ 1/2)
    (hd : joint (fun h => effort a (p h.1) h.2) < 1/144)
    (judge : T × Path n → ℝ) (hb : box judge) :
    ¬ (2/3 ≤ joint (fun h => Lr a (p h.1) h.2 * judge h) ∧
      joint (fun h => Lr (fun z => -a z) (p h.1) h.2 * judge h) ≤ 1/3) := by
  intro hboth
  have hW (j : T × Path n) : 0 ≤ jointWeight T n j :=
    mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
      (div_nonneg zero_le_one (pow_nonneg (by norm_num) _))
  have hN : ∑ j : T × Path n, jointWeight T n j = 1 := by
    have H := joint_one (T:=T) (n:=n)
    simpa [joint,avg] using H
  have htest (b : I → ℝ) (hc : ∀ z, |b z| ≤ 1/2) (k : T × Path n → ℝ)
      (hk : box k) :
      joint k - joint (fun j => Lr b (p j.1) j.2 * k j) ≤
        12 * joint (fun j => effort b (p j.1) j.2) + 1/12 := by
    have h := event_gap_entropy (jointWeight T n) (fun j => Lr b (p j.1) j.2) k
      hW hN (fun j => Lr_pos b (p j.1) hc j.2) (joint_likelihood b p) hk
    change joint k - joint (fun j => Lr b (p j.1) j.2 * k j) ≤
      12 * joint (fun j => -Real.log (Lr b (p j.1) j.2)) + 1/12 at h
    exact h.trans (by linarith [joint_entropy b p hc])
  by_cases hmid : 1/2 ≤ joint judge
  · have h := htest (fun z => -a z) (fun z => by simpa using ha z) judge hb
    simp only [effort_neg] at h
    linarith [hboth.2]
  · have h := htest a ha (fun j => 1-judge j)
      (fun j => ⟨sub_nonneg.mpr (hb j).2, sub_le_self _ (hb j).1⟩)
    have he : (fun j => Lr a (p j.1) j.2 * (1-judge j)) =
        (fun j => Lr a (p j.1) j.2 - Lr a (p j.1) j.2 * judge j) := by
      funext j; ring
    rw [he, joint_sub, joint_sub, joint_one, joint_likelihood] at h
    linarith [hboth.1]

end
end RiskModulus
