import Amplify
open scoped BigOperators
namespace RiskModulus
noncomputable section
open Classical
variable {X : Type*} [Fintype X]

instance (k : ℕ) : Fintype (Draws X k) := by
  induction k with
  | zero => change Fintype (ULift Unit); infer_instance
  | succ k ih => change Fintype (X × Draws X k); infer_instance

def pathMass (a : X → ℝ) : {k : ℕ} → Draws X k → ℝ
  | 0, _ => 1
  | k+1, w => a w.1 * pathMass a w.2

lemma pathMass_pos (a : X → ℝ) (h0 : ∀ x, 0 ≤ a x) {k : ℕ} (w : Draws X k) :
    0 ≤ pathMass a w := by
  induction k with
  | zero => exact zero_le_one
  | succ k ih => exact mul_nonneg (h0 w.1) (ih w.2)

lemma pathMass_sum (a : X → ℝ) {k : ℕ} (f : Draws X k → ℝ) :
    avg (pathMass a) f = integrate a f := by
  induction k with
  | zero =>
    change (∑ w : ULift Unit, 1 * f w) = f ⟨()⟩
    simp
  | succ k ih =>
    change (∑ w : X × Draws X k, (a w.1 * pathMass a w.2) * f w) =
      ∑ x : X, a x * integrate a (fun w : Draws X k => f (x,w))
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    rw [← ih (fun w => f (x,w)), avg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    ring

lemma pathMass_one (a : X → ℝ) (ha : ∑ x, a x = 1) (k : ℕ) :
    ∑ w : Draws X k, pathMass a w = 1 := by
  have h := pathMass_sum a (fun _ : Draws X k => (1:ℝ))
  rwa [integrate_const a ha, avg, show (∑ w : Draws X k, pathMass a w * 1) = ∑ w : Draws X k, pathMass a w by simp] at h

lemma integrate_finset_sum {J : Type*} [Fintype J] (s : Finset J) (a : X → ℝ)
    {k : ℕ} (f : J → Draws X k → ℝ) :
    integrate a (fun w => ∑ j ∈ s, f j w) = ∑ j ∈ s, integrate a (f j) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [← pathMass_sum]
    simp [avg]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, integrate_add, ih]

lemma Lr_nonneg {I : Type*} {n : ℕ} (a : I → ℝ) (t : Plan I n)
    (ha : ∀ z, |a z| ≤ 1) (w : Path n) : 0 ≤ Lr a t w := by
  induction t with
  | done => exact zero_le_one
  | ask z on ih =>
    have h := abs_le.mp (ha z)
    exact mul_nonneg (by split <;> linarith) (ih w.1 w.2)

variable {I J T : Type*} [Fintype I] [Fintype J] [Fintype T] [Nonempty T]

/-- Polynomially many target risks can be estimated using a common fixed
sampling distribution. The output choice does not depend on the true risks. -/
theorem fixed_design_profile {n : ℕ} (plan : T → Plan I n) (hn : n ≠ 0)
    (p : J → I → ℝ) (hp : ∀ j i, 0 ≤ p j i) (hp1 : ∀ j, ∑ i, p j i = 1)
    (ε : ℝ) (hε : 0 < ε) (hεmax : ε < 1/4)
    (out : T × Path n → J → ℝ)
    (hgood : ∀ μ : I → ℝ, box μ →
      2/3 ≤ joint (fun w => Lr (fun i => 2*μ i-1) (plan w.1) w.2 *
        (if ∀ j, |out w j - target (p j) μ| ≤ ε then 1 else 0))) :
    ∃ c : J → ℝ, (∀ j, 0 < c j) ∧
      ∀ (μ : I → ℝ), box μ → ∀ b : ℕ,
        let q := allocation plan
        let Z := Draws (I × Bool) (576*n)
        let estimate (w : Z) (j : J) := 1/2 + total (readout (p j) q (c j)) w / (576*n : ℕ)
        let final (w : Draws Z b) (j : J) := centerChoice (4*ε) (fun z => estimate z j) w
        let a := pathMass (bernMass q μ) (k:=576*n)
        integrate a (fun w => if ∃ j, 8*ε < |final w j - target (p j) μ| then 1 else 0)
          ≤ (Fintype.card J : ℝ) * (11/16:ℝ)^b := by
  have htarget (j : J) (μ : I → ℝ) (hμ : box μ) :
      2/3 ≤ joint (fun w => Lr (fun i => 2*μ i-1) (plan w.1) w.2 *
        (if |out w j - target (p j) μ| ≤ ε then 1 else 0)) := by
    apply (hgood μ hμ).trans
    apply joint_le
    intro w
    apply mul_le_mul_of_nonneg_left
    · split
      · rename_i h
        simp [h j]
      · split <;> norm_num
    · apply Lr_nonneg
      intro i
      rw [abs_le]
      constructor <;> linarith [(hμ i).1,(hμ i).2]
  have H (j : J) := adapt_to_block plan hn (p j) (hp j) (hp1 j) ε hε hεmax (fun w => out w j) (htarget j)
  let c (j : J) := Classical.choose (H j)
  have hc (j : J) : 0 < c j := (Classical.choose_spec (H j)).1
  refine ⟨c,hc,?_⟩
  intro μ hμ b
  dsimp only
  let q := allocation plan
  let Z := Draws (I × Bool) (576*n)
  let base := bernMass q μ
  let a : Z → ℝ := pathMass base
  let estimate (z : Z) (j : J) := (1:ℝ)/2 + total (readout (p j) q (c j)) z / (576*n : ℕ)
  let final (w : Draws Z b) (j : J) := centerChoice (4*ε) (fun z => estimate z j) w
  let fail (j : J) (w : Draws Z b) : ℝ := if 8*ε < |final w j - target (p j) μ| then 1 else 0
  have h_one : ∑ w, a w = 1 := pathMass_one base (bernMass_sum q μ (allocation_sum plan hn)) _
  have h_pos (z : Z) : 0 ≤ a z := pathMass_pos base (mass_pos q μ (allocation_nonneg plan) hμ) z
  have hf (j : J) : integrate a (fail j) ≤ (11/16:ℝ)^b := by
    have hj := (Classical.choose_spec (H j)).2 μ hμ
    have hblock : avg a (fun z => if 4*ε < |estimate z j - target (p j) μ| then 1 else 0) ≤ 1/8 := by
      rw [pathMass_sum]
      exact hj
    have h := amplification a h_one h_pos (4*ε) (target (p j) μ) (fun z => estimate z j) hblock b
    simpa [fail,final,show 2*(4*ε) = 8*ε by ring] using h
  change integrate a (fun w => if ∃ j, 8*ε < |final w j - target (p j) μ| then (1:ℝ) else 0) ≤ _
  refine le_trans (b := integrate a (fun w => ∑ j, fail j w)) ?_ ?_
  · apply integrate_le a h_pos
    intro w
    have hF (j : J) : 0 ≤ fail j w := by unfold fail; split <;> norm_num
    split
    · rename_i h
      obtain ⟨j,hj⟩ := h
      have hs := Finset.single_le_sum (s := (Finset.univ : Finset J)) (fun i _ => hF i) (Finset.mem_univ j)
      simpa [fail, hj] using hs
    · exact Finset.sum_nonneg (fun j _ => hF j)
  · rw [integrate_finset_sum]
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset J)) (fun j _ => hf j)
    simpa using hh

end
end RiskModulus
