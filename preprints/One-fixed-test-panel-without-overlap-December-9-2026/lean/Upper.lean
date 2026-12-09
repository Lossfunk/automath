import Profile
open scoped BigOperators
namespace RiskModulus
noncomputable section
variable {I : Type*} [Fintype I]

def bernMass (q μ : I → ℝ) (z : I × Bool) : ℝ :=
  q z.1 * (if z.2 then μ z.1 else 1 - μ z.1)

def center (b : Bool) : ℝ := if b then 1/2 else -1/2

def readout (p q : I → ℝ) (c : ℝ) (z : I × Bool) : ℝ :=
  (c * mask p q c z.1) * center z.2

def target (p μ : I → ℝ) : ℝ := dot p μ

theorem mass_pos (q μ : I → ℝ) (hq : ∀ i, 0 ≤ q i) (hμ : box μ) :
    ∀ z, 0 ≤ bernMass q μ z := by
  intro ⟨i,b⟩
  unfold bernMass
  exact mul_nonneg (hq i) (by cases b <;> simp [(hμ i).1, sub_nonneg.mpr (hμ i).2])

lemma bernMass_sum (q μ : I → ℝ) (hq : ∑ i, q i = 1) :
    (∑ z, bernMass q μ z) = 1 := by
  rw [Fintype.sum_prod_type, ← hq]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp [bernMass]
  ring

theorem bias_clipped (p q μ : I → ℝ) (c : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (hp1 : ∑ i, p i = 1) (hc : 0 < c) (hμ : box μ) :
    |(1/2 + avg (bernMass q μ) (readout p q c)) - target p μ| ≤
      (∑ i, (p i - retained p q c i))/2 := by
  have hmean : avg (bernMass q μ) (readout p q c) =
      ∑ i, retained p q c i * (μ i - 1/2) := by
    unfold avg
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_bool, retained_mask p q c hp hq hc]
    simp [bernMass, readout, center]
    ring
  have hidentity : (1/2 + avg (bernMass q μ) (readout p q c)) - target p μ =
      ∑ i, (p i - retained p q c i) * (1/2 - μ i) := by
    rw [hmean]
    have hhalf : (1:ℝ)/2 = ∑ i, p i * (1/2) := by rw [← Finset.sum_mul, hp1, one_mul]
    have hsub := congrArg (fun x : ℝ => (x + (∑ i, retained p q c i * (μ i - 1/2))) - target p μ) hhalf
    refine hsub.trans ?_
    dsimp only
    unfold target dot
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hidentity, show (∑ i, (p i - retained p q c i)) / 2 =
      ∑ i, (p i - retained p q c i) * (2:ℝ)⁻¹ by
        rw [div_eq_mul_inv, Finset.sum_mul]]
  rw [abs_le]
  constructor
  · rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hh := mul_le_mul_of_nonneg_left (show -(2:ℝ)⁻¹ ≤ 1/2-μ i by linarith [(hμ i).2])
      (sub_nonneg.mpr (min_le_left (p i) (c*q i)))
    simpa [retained, mul_neg] using hh
  · apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (by linarith [(hμ i).1])
      (sub_nonneg.mpr (min_le_left (p i) (c*q i)))

theorem second_moment_clipped (p q μ : I → ℝ) (c : ℝ) :
    avg (bernMass q μ) (fun z => (readout p q c z)^2) =
      c^2 * energy q (mask p q c) / 4 := by
  unfold avg energy
  rw [Fintype.sum_prod_type, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp [bernMass, readout, center]
  ring

lemma target_sep (p g : I → ℝ) :
    target p (fun i => 1/2 + g i/4) - target p (fun i => 1/2 - g i/4) =
      dot p g / 2 := by
  unfold target dot
  rw [← Finset.sum_sub_distrib]
  conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable {T : Type*} [Fintype T] [Nonempty T]

theorem necessary_design {n : ℕ} (plan : T → Plan I n) (hn : n ≠ 0)
    (p : I → ℝ) (ε : ℝ) (g : I → ℝ) (hg : box g)
    (out : T × Path n → ℝ)
    (hgood : ∀ μ : I → ℝ, box μ →
      2/3 ≤ joint (fun w => Lr (fun i => 2*μ i-1) (plan w.1) w.2 *
        (if |out w - target p μ| ≤ ε then 1 else 0))) :
    (n : ℝ) * energy (allocation plan) g < 1/36 → dot p g ≤ 4*ε := by
  intro hsmall
  by_contra! hbig
  let plus : I → ℝ := fun i => 1/2 + g i/4
  let minus : I → ℝ := fun i => 1/2 - g i/4
  have hp : box plus := fun i => ⟨by dsimp [plus]; linarith [(hg i).1], by dsimp [plus]; linarith [(hg i).2]⟩
  have hm : box minus := fun i => ⟨by dsimp [minus]; linarith [(hg i).2], by dsimp [minus]; linarith [(hg i).1]⟩
  have hep : (fun i => 2*plus i-1) = (fun i => g i/2) := by funext i; dsimp [plus]; ring
  have hem : (fun i => 2*minus i-1) = (fun i => -(g i/2)) := by funext i; dsimp [minus]; ring
  have h1 := hgood plus hp
  have h2 := hgood minus hm
  rw [hep] at h1
  rw [hem] at h2
  exact adaptive_profile_lower plan hn p ε g hg hsmall hbig (target p plus) (target p minus)
    (target_sep p g) out ⟨h1,h2⟩

end
end RiskModulus
