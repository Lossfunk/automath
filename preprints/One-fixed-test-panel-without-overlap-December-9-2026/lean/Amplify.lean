import Convert
open scoped BigOperators
namespace RiskModulus
noncomputable section
open Classical
variable {X : Type*} [Fintype X]

def count (P : X → Prop) : {b : ℕ} → Draws X b → ℕ
  | 0, _ => 0
  | b+1, w => (if P w.1 then 1 else 0) + count P w.2

lemma count_compl (P : X → Prop) {b : ℕ} (w : Draws X b) :
    count P w + count (fun z => ¬ P z) w = b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have hh := ih w.2
    by_cases h : P w.1 <;> simp [count,h] <;> omega

lemma count_overlap (P Q : X → Prop) {b : ℕ} (w : Draws X b)
    (h : b < 2*count P w) (h' : b < 2*count Q w) :
    ∃ z, P z ∧ Q z := by
  by_contra! hf
  suffices H : count P w + count Q w ≤ b by omega
  clear h h'
  induction b with
  | zero => exact le_rfl
  | succ b ih =>
    have hi := ih w.2
    have hh := hf w.1
    -- The two predicates cannot both hold at any observed block.
    by_cases hP : P w.1 <;> by_cases hQ : Q w.1 <;> simp [count,hP,hQ] at *
    all_goals omega

def centerChoice (r : ℝ) (score : X → ℝ) {b : ℕ} (w : Draws X b) : ℝ :=
  if H : ∃ u : ℝ, b < 2 * count (fun z => |score z - u| ≤ r) w then
    Classical.choose H else 0

lemma centerChoice_good (r goal : ℝ) (score : X → ℝ) {b : ℕ} (w : Draws X b)
    (h : 2 * count (fun z => r < |score z - goal|) w < b) :
    |centerChoice r score w - goal| ≤ 2*r := by
  let P := fun z => |score z - goal| ≤ r
  have hp : b < 2 * count P w := by
    have hsum := count_compl P w
    simp only [not_le, P] at hsum
    change b < 2 * count (fun z => |score z - goal| ≤ r) w
    omega
  have he : ∃ u : ℝ, b < 2 * count (fun z => |score z-u| ≤ r) w := ⟨goal,hp⟩
  let y := Classical.choose he
  let Q := fun z => |score z-y| ≤ r
  have hy : b < 2 * count Q w := Classical.choose_spec he
  obtain ⟨z,hz1,hz2⟩ := count_overlap P Q w hp hy
  rw [centerChoice, dif_pos he]
  change |y-goal| ≤ 2*r
  have hre : y-goal = (y-score z) + (score z-goal) := by ring
  rw [hre]
  have H := abs_add_le (y-score z) (score z-goal)
  rw [abs_sub_comm y (score z)] at H
  exact H.trans (by linarith [show |score z-goal| ≤ r from hz1, show |score z-y| ≤ r from hz2])

lemma mass_count_pow (a : X → ℝ) (ha : ∑ x, a x = 1) (P : X → Prop) (b : ℕ) :
    integrate a (fun w : Draws X b => (4:ℝ)^(count P w)) =
      (1 + 3 * avg a (fun z => if P z then 1 else 0))^b := by
  let μ := 1 + 3 * avg a (fun z => if P z then 1 else 0)
  change _ = μ^b
  induction b with
  | zero => rfl
  | succ b ih =>
    have he (x : X) : (fun w : Draws X b => (4:ℝ)^(count P (b:=b+1) (x,w))) =
      (fun w : Draws X b => (4:ℝ)^(count P w) * (if P x then 4 else 1)) := by
      funext w
      simp only [count, pow_add]
      split <;> norm_num <;> ring
    change (∑ x, a x * integrate a (fun w : Draws X b => (4:ℝ)^(count P (b:=b+1) (x,w)))) = _
    simp_rw [he, integrate_mul, ih]
    have hf : (∑ i : X, a i * (if P i then (4:ℝ) else 1)) = μ := by
      dsimp [μ, avg]
      calc
        _ = (∑ i : X, a i) + 3 * (∑ i : X, a i * (if P i then 1 else 0)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          split <;> ring
        _ = _ := by rw [ha]
    rw [pow_succ,← hf,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

lemma majority_prob (a : X → ℝ) (ha : ∑ x, a x = 1) (h0 : ∀ x, 0 ≤ a x)
    (P : X → Prop) (hP : avg a (fun z => if P z then 1 else 0) ≤ 1/8) (b : ℕ) :
    integrate a (fun w : Draws X b => if b ≤ 2*count P w then 1 else 0) ≤ (11/16:ℝ)^b := by
  have hpt (w : Draws X b) : (if b ≤ 2*count P w then (1:ℝ) else 0)
      ≤ (4:ℝ)^(count P w) * ((2:ℝ)^b)⁻¹ := by
    have hp : 0 < (2:ℝ)^b := pow_pos (by norm_num) _
    split
    · rename_i hh
      rw [← div_eq_mul_inv, le_div_iff₀ hp, one_mul]
      calc
        _ ≤ (2:ℝ)^(2*count P w) := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hh
        _ = _ := by rw [pow_mul]; norm_num
    · exact mul_nonneg (pow_nonneg (by norm_num) _) (inv_nonneg.mpr hp.le)
  apply (integrate_le a h0 _ _ hpt).trans
  rw [integrate_mul, mass_count_pow a ha P, ← div_eq_mul_inv, ← div_pow]
  have hp0 : 0 ≤ avg a (fun z => if P z then 1 else 0) := by
    unfold avg
    exact Finset.sum_nonneg (fun z _ => mul_nonneg (h0 z) (by by_cases hz : P z <;> simp [hz]))
  apply pow_le_pow_left₀ (by linarith) (by linarith)

theorem amplification (a : X → ℝ) (ha : ∑ x, a x = 1) (h0 : ∀ x, 0 ≤ a x)
    (r goal : ℝ) (score : X → ℝ)
    (hs : avg a (fun z => if r < |score z-goal| then 1 else 0) ≤ 1/8) (b : ℕ) :
    integrate a (fun w : Draws X b => if 2*r < |centerChoice r score w-goal| then 1 else 0) ≤ (11/16:ℝ)^b := by
  apply le_trans (?_ : _ ≤ integrate a (fun w : Draws X b =>
    if b ≤ 2*count (fun z => r < |score z-goal|) w then 1 else 0)) (majority_prob a ha h0 _ hs b)
  apply integrate_le a h0
  intro w
  split
  · rename_i h
    have hh : b ≤ 2*count (fun z => r < |score z-goal|) w := by
      by_contra! H
      exact (not_le.mpr h) (centerChoice_good r goal score w H)
    simp [hh]
  · split <;> norm_num

end
end RiskModulus
