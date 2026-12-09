import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace RiskModulus
noncomputable section

variable {I : Type*} [Fintype I]

def dot (p g : I → ℝ) : ℝ := ∑ i, p i * g i
def energy (q g : I → ℝ) : ℝ := ∑ i, q i * (g i)^2
def box (g : I → ℝ) : Prop := ∀ i, 0 ≤ g i ∧ g i ≤ 1

def mask (p q : I → ℝ) (c : ℝ) : I → ℝ :=
  fun i => if q i = 0 then 1 else min 1 (p i / (c * q i))

def retained (p q : I → ℝ) (c : ℝ) : I → ℝ :=
  fun i => min (p i) (c * q i)

lemma mask_box (p q : I → ℝ) (c : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (hc : 0 < c) : box (mask p q c) := by
  intro i
  unfold mask
  split
  · simp
  · exact ⟨le_min zero_le_one (div_nonneg (hp i) (mul_nonneg hc.le (hq i))), min_le_left _ _⟩

lemma retained_mask (p q : I → ℝ) (c : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (hc : 0 < c) (i : I) :
    retained p q c i = (c * q i) * mask p q c i := by
  by_cases hz : q i = 0
  · simp [mask, retained, hz, min_eq_right (hp i)]
  · have hqc : 0 < c * q i := mul_pos hc (lt_of_le_of_ne (hq i) (Ne.symm hz))
    by_cases hw : p i ≤ c * q i
    · have hr : p i / (c * q i) ≤ 1 := (div_le_iff₀ hqc).mpr (by simpa using hw)
      simp [mask, retained, hz, min_eq_left hw, min_eq_right hr, mul_div_cancel₀, hqc.ne']
    · have hw' : c * q i ≤ p i := le_of_not_ge hw
      have hr : 1 ≤ p i / (c * q i) := (le_div_iff₀ hqc).mpr (by simpa using hw')
      simp [mask, retained, hz, min_eq_right hw', min_eq_left hr]

lemma missing_saturation (p q : I → ℝ) (c : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (hc : 0 < c) (i : I) :
    (p i - retained p q c i) * mask p q c i = p i - retained p q c i := by
  by_cases hz : q i = 0
  · simp [mask, hz]
  · by_cases hw : p i ≤ c * q i
    · simp [retained, min_eq_left hw]
    · have hqc : 0 < c * q i := mul_pos hc (lt_of_le_of_ne (hq i) (Ne.symm hz))
      have hr : 1 ≤ p i / (c * q i) := (le_div_iff₀ hqc).mpr (by simpa using le_of_not_ge hw)
      simp [mask, hz, min_eq_left hr]

lemma cross_le (q g h : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (henergy : energy q g ≤ energy q h) :
    (∑ i, q i * g i * h i) ≤ energy q h := by
  have hs : 0 ≤ ∑ i, q i * (g i - h i)^2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hq i) (sq_nonneg _))
  have he : (∑ i, q i * (g i - h i)^2) =
      energy q g + energy q h - 2 * (∑ i, q i * g i * h i) := by
    unfold energy
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [he] at hs
  linarith

theorem clipped_modulus (p q : I → ℝ) (c : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (hc : 0 < c) :
    let h := mask p q c
    let w := retained p q c
    box h ∧ (∀ g : I → ℝ, box g → energy q g ≤ energy q h → dot p g ≤ dot p h) ∧
      dot p h = (∑ i, (p i - w i)) + c * energy q h := by
  dsimp
  let h := mask p q c
  let w := retained p q c
  refine ⟨mask_box p q c hp hq hc, ?_, ?_⟩
  · intro g hg he
    have hsplit (t : I → ℝ) : dot p t = (∑ i, (p i-w i) * t i) + c * ∑ i, q i * t i * h i := by
      unfold dot
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [w, h]
      rw [retained_mask p q c hp hq hc]
      ring
    rw [hsplit g, hsplit h]
    apply add_le_add
    · apply Finset.sum_le_sum
      intro i _
      change (p i - retained p q c i) * g i ≤ (p i - retained p q c i) * mask p q c i
      rw [missing_saturation p q c hp hq hc i]
      simpa [retained] using
        (mul_le_mul_of_nonneg_left (hg i).2 (sub_nonneg.mpr (min_le_left (p i) (c * q i))))
    · apply mul_le_mul_of_nonneg_left _ hc.le
      have hh := cross_le q g h hq he
      convert hh using 1
      unfold energy
      apply Finset.sum_congr rfl
      intro i _
      ring
  · unfold dot energy
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hs := missing_saturation p q c hp hq hc i
    have hw := retained_mask p q c hp hq hc i
    calc
      p i * mask p q c i =
          (p i - retained p q c i)*mask p q c i + retained p q c i * mask p q c i := by ring
      _ = _ := by rw [hs, hw]; ring

end
end RiskModulus
