import Samples
open scoped BigOperators
namespace RiskModulus
noncomputable section
variable {I T : Type*} [Fintype I] [Fintype T] [Nonempty T]

/-- Adaptive success at ε implies a fixed iid design whose clipped estimate,
for each target separately in a shared block, is within 4ε except for mass ≤1/8. -/
theorem adapt_to_block {n : ℕ} (plan : T → Plan I n) (hn : n ≠ 0)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (ε : ℝ) (hε : 0 < ε) (hεmax : ε < 1/4)
    (out : T × Path n → ℝ)
    (hgood : ∀ μ : I → ℝ, box μ →
      2/3 ≤ joint (fun w => Lr (fun i => 2*μ i-1) (plan w.1) w.2 *
        (if |out w - target p μ| ≤ ε then 1 else 0))) :
    ∃ c > 0, ∀ μ : I → ℝ, box μ →
      let q := allocation plan
      let estimate (w : Draws (I × Bool) (576*n)) :=
         1/2 + total (readout p q c) w / (576*n : ℕ)
      integrate (bernMass q μ) (fun w => if 4*ε < |estimate w - target p μ| then 1 else 0) ≤ 1/8 := by
  let q := allocation plan
  let r : ℝ := 1/(72*(n:ℝ))
  let k := 576*n
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  have hr : 0 < r := by dsimp [r]; exact div_pos one_pos (mul_pos (by norm_num) hnpos)
  have hnr : (n:ℝ)*r = 1/72 := by
    dsimp [r]
    field_simp; ring
  have hqr : (k : ℝ)*r = 8 := by dsimp [k]; push_cast; nlinarith [hnr]
  have hcap : r < energy q (supported p q) := by
    by_contra h
    let G : I → ℝ := fun i => if q i = 0 then 1 else supported p q i
    have hb : box G := by
      intro i
      unfold G supported
      by_cases a : q i = 0 <;> by_cases b : 0 < p i ∧ 0 < q i <;> simp [a,b]
    have he : energy q G = energy q (supported p q) := by
      unfold energy
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : q i = 0 <;> simp [G,hi]
    have hg : dot p G = 1 := by
      unfold dot
      rw [← hp1]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : q i = 0
      · simp [G,hi]
      · by_cases hpi : p i = 0
        · simp [hpi]
        · have hp' := lt_of_le_of_ne (hp i) (Ne.symm hpi)
          have hq' := lt_of_le_of_ne (allocation_nonneg plan i) (Ne.symm hi)
          simp [G,supported,hi,hp',show 0 < q i from hq']
    have H := necessary_design plan hn p ε G hb out hgood
    have H' : (n:ℝ) * energy q G < 1/36 := by
      rw [he]
      linarith [mul_le_mul_of_nonneg_left (le_of_not_gt h) hnpos.le]
    linarith [H H']
  obtain ⟨c,hc,hcert⟩ := modulus_at_any_budget p q r hp (allocation_nonneg plan) hr hcap
  have H := necessary_design plan hn p ε (mask p q c) (mask_box p q c hp (allocation_nonneg plan) hc) out hgood
  have hm : dot p (mask p q c) ≤ 4*ε := H (by rw [hcert]; linarith)
  have heq := (clipped_modulus p q c hp (allocation_nonneg plan) hc).2.2
  let m := ∑ i, (p i - retained p q c i)
  have hmiss : 0 ≤ m := Finset.sum_nonneg fun i _ => sub_nonneg.mpr (min_le_left (p i) (c*q i))
  have hbudget : m + c*r ≤ 4*ε := by rw [hcert] at heq; linarith [heq]
  have hcε : c*r ≤ 4*ε := by linarith
  refine ⟨c,hc,?_⟩
  intro μ hμ
  dsimp
  let a := bernMass q μ
  let f := readout p q c
  have hvar : avg a (fun z => (f z)^2) = c^2*r/4 := by
    dsimp [a,f]
    rw [second_moment_clipped,hcert]
  have hcmp : avg a (fun z => (f z)^2) / ((k:ℝ) * (2*ε)^2) ≤ 1/8 := by
    have hk : 0 < (k:ℝ) := by dsimp [k]; push_cast; linarith
    have hsq : 0 < (2*ε)^2 := sq_pos_of_pos (by linarith)
    rw [hvar, div_le_iff₀ (mul_pos hk hsq)]
    apply (mul_le_mul_right hr).mp
    nlinarith only [hqr, congrArg (fun x : ℝ => x * ε^2) hqr,
      mul_self_le_mul_self (mul_nonneg hc.le hr.le) hcε]
  have hBias : |1/2 + avg a f - target p μ| ≤ 2*ε :=
    (bias_clipped p q μ c hp (allocation_nonneg plan) hp1 hc hμ).trans (by change m/2 ≤ 2*ε; linarith [mul_nonneg hc.le hr.le])
  have hkpos : 0 < k := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hn)
  have hs := sample_bound a f (bernMass_sum q μ (allocation_sum plan hn))
    (mass_pos q μ (allocation_nonneg plan) hμ) k hkpos (2*ε) (by linarith)
  apply le_trans (?_ : _ ≤ integrate a (fun w : Draws (I × Bool) k =>
    if 2*ε < |total f w/(k:ℝ) - avg a f| then 1 else 0)) (hs.trans hcmp)
  apply integrate_le a (mass_pos q μ (allocation_nonneg plan) hμ)
  intro w
  change (if 4*ε < |(1/2 + total f w / k) - target p μ| then (1:ℝ) else 0) ≤ _
  split
  · rename_i h
    have hx : 2*ε < |total f w/k - avg a f| := by
      have ht := abs_add_le (total f w/k - avg a f) (1/2+avg a f-target p μ)
      have hre : (total f w/k-avg a f) + (1/2+avg a f-target p μ) =
          (1/2 + total f w/k)-target p μ := by ring
      rw [hre] at ht
      linarith
    simp [hx]
  · split <;> norm_num

end
end RiskModulus
