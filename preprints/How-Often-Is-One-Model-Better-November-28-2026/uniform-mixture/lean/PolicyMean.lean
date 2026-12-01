import PolicyProduct

noncomputable section
open scoped BigOperators
namespace UniformPolicy

variable {A : Type*} [Fintype A]

def unzipEquiv (n : ℕ) : (Fin n → A×A) ≃ (Fin n → A) × (Fin n → A) where
  toFun w := (fun i => (w i).1,fun i => (w i).2)
  invFun xy i := (xy.1 i,xy.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype A] in
theorem pairMass_unzip {n : ℕ} (p : Fin n → A → ℝ) (w : Fin n → A×A) :
    pairMass (fun i => i) p w = productMass p (fun i => (w i).1) *
      productMass p (fun i => (w i).2) := by
  unfold pairMass productMass
  exact Finset.prod_mul_distrib

theorem joint_separate {n : ℕ} (p : Fin n → A → ℝ)
    (f : (Fin n→A) → (Fin n→A) → ℝ) :
    (∑ w,pairMass (fun i => i) p w*f (fun i => (w i).1) (fun i => (w i).2)) =
      ∑ x,productMass p x*∑ y,productMass p y*f x y := by
  rw [Fintype.sum_equiv (unzipEquiv n) _
    (fun w => productMass p w.1 * productMass p w.2 * f w.1 w.2)
    (fun w => by simp only [pairMass_unzip,unzipEquiv,Equiv.coe_fn_mk])]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem variation_sub_sq {M : ℕ} (f g : Fin (M+1) → ℝ) :
    (totalVariation (fun j => f j-g j))^2 ≤
      2*(totalVariation f)^2+2*(totalVariation g)^2 := by
  have h : totalVariation (fun j => f j-g j) ≤ totalVariation f+totalVariation g := by
    unfold totalVariation
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _ => abs_sub_le (f j) 0 (g j) |>.trans_eq (by simp))
  have h₁ := pow_le_pow_left₀ (totalVariation_nonneg _) h 2
  nlinarith only [h₁,sq_nonneg (totalVariation f-totalVariation g)]

omit [Fintype A] in
theorem ghost_rhs {n M : ℕ} (Y : Fin n → A → Fin (M+1) → ℝ) (w : Fin n → A×A) :
    4*((packed (fun i => i) w).map
        fun r => (r.2*totalVariation (diffIncrements Y r.1))^2).sum ≤
      ∑ i : Fin n, (8*(totalVariation (Y i (w i).1))^2+8*(totalVariation (Y i (w i).2))^2) := by
  simp only [packed, List.map_ofFn, list_sum_ofFn, Function.comp_def, one_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := variation_sub_sq (Y i (w i).1) (Y i (w i).2)
  change (totalVariation (diffIncrements Y (i,(w i).1,(w i).2)))^2 ≤ _ at h
  linarith only [h]

theorem pairedEnergy {n : ℕ} (p : Fin n → A → ℝ) (hn : ∀ i,(∑ a,p i a)=1)
    (B : Fin n → A → ℝ) :
    (∑ w : Fin n → A×A,pairMass (fun i => i) p w * (∑ i : Fin n, (8 * B i (w i).1+8*B i (w i).2))) =
      16*∑ i,∑ a,p i a*B i a := by
  let Φ : (Fin n→A) → ℝ := fun x => ∑ i,8*B i (x i)
  have hs (x y : Fin n→A) :
      (∑ i : Fin n,(8*B i (x i)+8*B i (y i)))=Φ x+Φ y :=
    Finset.sum_add_distrib
  rw [joint_separate p (fun x y => ∑ i : Fin n,(8*B i (x i)+8*B i (y i)))]
  simp only [hs]
  have hμ : (∑ y,productMass p y*Φ y) = 8*∑ i,∑ a,p i a*B i a := by
    unfold Φ
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [productMass_marginal p hn i (fun a => 8*B i a)]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hinner (x : Fin n→A) :
      (∑ y,productMass p y*(Φ x+Φ y))=Φ x+(∑ y,productMass p y*Φ y) := by
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,productMass_sum p hn,one_mul]
  calc
    _ = ∑ x,productMass p x*(Φ x+(∑ y,productMass p y*Φ y)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hinner x]
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib]
      have hc : (∑ x,productMass p x*(∑ y,productMass p y*Φ y)) =
          ∑ y,productMass p y*Φ y := by
        rw [← Finset.sum_mul,productMass_sum p hn,one_mul]
      rw [hc,hμ]
      ring

theorem finite_functional_mean {n M : ℕ}
    (p : Fin n → A → ℝ) (hp : ∀ i a,0≤p i a) (hn : ∀ i,(∑ a,p i a)=1)
    (Y : Fin n → A → Fin (M+1) → ℝ) :
    let f : (Fin n→A) → ℕ → ℝ := fun w t => incrementsCurve (fun i => Y i (w i)) t
    (∑ w,productMass p w * maxSquared M (fun t => f w t-meanCurve (productMass p) f t)) ≤
      16 * ∑ i,∑ a,p i a*(totalVariation (Y i a))^2 := by
  dsimp only
  let f : (Fin n→A) → ℕ → ℝ := fun w t => incrementsCurve (fun i => Y i (w i)) t
  have h := averaged_center_le_ghost _ (productMass_nonneg p hp) (productMass_sum p hn) f M
  apply h.trans
  rw [← joint_separate p (fun x y => maxSquared M (fun t => f x t-f y t))]
  simp only [f,← packed_ghost_peak Y]
  rw [← joint_product (fun (i : Fin n) => i) p (variationPeak (diffIncrements Y))]
  apply (ghost_grid_free (List.ofFn (fun (i : Fin n) => i)) p hp Y).trans
  rw [joint_product]
  have h₂ := pairedEnergy p hn (fun i a => (totalVariation (Y i a))^2)
  rw [← h₂]
  apply Finset.sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_left (ghost_rhs Y w)
  rw [pairMass_unzip]
  exact mul_nonneg (productMass_nonneg p hp _) (productMass_nonneg p hp _)

end UniformPolicy
#print axioms UniformPolicy.finite_functional_mean

