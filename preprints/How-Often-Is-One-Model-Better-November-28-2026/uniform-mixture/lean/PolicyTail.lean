import PolicyMean

noncomputable section
open scoped BigOperators
namespace UniformPolicy
variable {A : Type*} [Fintype A]

def badMass {X : Type*} [Fintype X] (p : X→ℝ) (F : X→ℝ) (z : ℝ) : ℝ :=
  ∑ w,p w*(if z < F w then 1 else 0)

theorem badMass_mul_le {X : Type*} [Fintype X] (p : X→ℝ) (F : X→ℝ) (z : ℝ)
    (hp : ∀ w,0≤p w) (hF : ∀ w,0≤F w) :
    z*badMass p F z ≤ ∑ w,p w*F w := by
  unfold badMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  by_cases h : z < F w
  · simpa only [h,if_true,mul_one,mul_comm z] using
      mul_le_mul_of_nonneg_left h.le (hp w)
  · simpa only [h,if_false,mul_zero] using mul_nonneg (hp w) (hF w)

theorem maxSquared_nonneg (L : ℕ) (f : ℕ→ℝ) : 0≤maxSquared L f := by
  exact (sq_nonneg (f 0)).trans <|
    Finset.le_sup' (fun t => f t^2) (Finset.mem_range.mpr (Nat.succ_pos _))

theorem functional_mean_tail {n M : ℕ}
    (p : Fin n → A → ℝ) (hp : ∀ i a,0≤p i a) (hn : ∀ i,(∑ a,p i a)=1)
    (Y : Fin n → A → Fin (M+1) → ℝ) (u : ℝ) (hu : 0<u) :
    let f : (Fin n→A) → ℕ → ℝ := fun w t => incrementsCurve (fun i => Y i (w i)) t
    badMass (productMass p)
      (fun w => maxSquared M (fun t => f w t-meanCurve (productMass p) f t)) (u^2) ≤
      (16 * ∑ i,∑ a,p i a*(totalVariation (Y i a))^2)/(u^2) := by
  dsimp only
  rw [le_div_iff₀ (sq_pos_of_pos hu), mul_comm _ (u^2)]
  apply (badMass_mul_le _ _ _ (productMass_nonneg p hp) (fun _ => maxSquared_nonneg ..)).trans
  exact finite_functional_mean p hp hn Y

end UniformPolicy
#print axioms UniformPolicy.functional_mean_tail

