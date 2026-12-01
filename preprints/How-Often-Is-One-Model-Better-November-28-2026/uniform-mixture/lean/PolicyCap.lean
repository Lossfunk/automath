import PolicyCurve

noncomputable section
open scoped BigOperators
namespace UniformPolicy
attribute [local instance] Classical.propDecidable

variable {A : Type*} [Fintype A] {n M : ℕ}
abbrev Grid (M : ℕ) := Fin (M+1) → ℝ

def blockSum (Y : Fin n → A → Grid M) (w : Fin n→A) (j : Fin (M+1)) : ℝ :=
  ∑ i,Y i (w i) j

def blockCost (C : Fin n→A→ℕ) (w : Fin n→A) : ℕ :=
  ∑ i,C i (w i)

def cappedGrid (Y : Fin n→A→Grid M) (C : Fin n→A→ℕ) (B : ℕ) (w : Fin n→A) :
    Option (Grid M) :=
  if blockCost C w ≤ B then some (fun j => blockSum Y w j/(n:ℝ)) else none

def blockCenter (p : Fin n→A→ℝ) (Y : Fin n→A→Grid M) (j : Fin (M+1)) : ℝ :=
  (∑ w,productMass p w*blockSum Y w j)/(n:ℝ)

def costBound (p : Fin n→A→ℝ) (C : Fin n→A→ℕ) : ℝ :=
  ∑ i,∑ a,p i a*(C i a:ℝ)

theorem blockCost_expect (p : Fin n→A→ℝ) (C : Fin n→A→ℕ)
    (h : ∀ i, (∑ a,p i a)=1) :
    (∑ w,productMass p w*(blockCost C w:ℝ)) = costBound p C := by
  simp only [blockCost,Nat.cast_sum,Finset.mul_sum,costBound]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact productMass_marginal p h i (fun a => (C i a:ℝ))

theorem cap_grid_tail (p : Fin n→A→ℝ) (hp : ∀ i a,0≤p i a) (hn : ∀ i,(∑ a,p i a)=1)
    (Y : Fin n→A→Grid M) (C : Fin n→A→ℕ) (B : ℕ) (s : ℝ) (hB : 0<B) (hs : 0<s)
    (hN : 0<n) :
    (∑ w,productMass p w * (if ¬ (cappedGrid Y C B w).elim False
      (fun g => ∀ j,|g j-blockCenter p Y j|≤s) then 1 else 0)) ≤
      (16*∑ i,∑ a,p i a*(totalVariation (gridIncrements (Y i a)))^2)/((n:ℝ)*s)^2 +
        costBound p C/(B:ℝ) := by
  classical
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hN
  have hB' : 0 < (B:ℝ) := by exact_mod_cast hB
  have hcost : (∑ w,productMass p w * (if B < blockCost C w then 1 else 0)) ≤
      costBound p C/(B:ℝ) := by
    rw [le_div_iff₀ hB',mul_comm _ (B:ℝ),← blockCost_expect p C hn]
    simpa only [badMass,Nat.cast_lt] using badMass_mul_le (productMass p)
      (fun w => (blockCost C w:ℝ)) (B:ℝ)
      (productMass_nonneg p hp) (fun w => Nat.cast_nonneg _)
  let bad (w : Fin n→A) : Prop := ∃ j, (n:ℝ)*s <
    |blockSum Y w j - ∑ v,productMass p v*blockSum Y v j|
  let x : ℝ := ∑ w,productMass p w*(if bad w then 1 else 0)
  have htail : x ≤ _ := curve_grid_tail p hp hn Y ((n:ℝ)*s) (mul_pos hn' hs)
  calc
    _ ≤ ∑ w,productMass p w*((if bad w then 1 else 0)+(if B<blockCost C w then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro w _
      apply mul_le_mul_of_nonneg_left _ (productMass_nonneg p hp w)
      by_cases hc : blockCost C w≤B
      · simp only [cappedGrid,hc,if_true,Option.elim,not_lt_of_ge hc,if_false,add_zero]
        by_cases hu : ∀ j, |blockSum Y w j / (n:ℝ) - blockCenter p Y j| ≤ s
        · rw [if_neg (not_not.mpr hu)]
          split <;> norm_num
        · push_neg at hu
          obtain ⟨j,hj⟩ := hu
          have hv : bad w := by
            use j
            have he : |blockSum Y w j / (n:ℝ) - blockCenter p Y j| =
                |blockSum Y w j-∑ v,productMass p v*blockSum Y v j| / (n:ℝ) := by
              rw [blockCenter,← sub_div,abs_div,abs_of_pos hn']
            rwa [he,lt_div_iff₀ hn',mul_comm] at hj
          rw [if_pos hv]; split <;> norm_num
      · have hf : B<blockCost C w := lt_of_not_ge hc
        simp only [cappedGrid,hc,if_false,Option.elim,not_false_eq_true,if_true,hf]
        split <;> norm_num
    _ = x + ∑ w,productMass p w * (if B < blockCost C w then 1 else 0) := by
      simp only [x,mul_add,Finset.sum_add_distrib]
    _ ≤ _ := add_le_add htail hcost

end UniformPolicy
#print axioms UniformPolicy.cap_grid_tail
