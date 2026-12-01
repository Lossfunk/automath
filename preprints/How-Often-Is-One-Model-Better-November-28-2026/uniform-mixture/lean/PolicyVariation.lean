import PolicySelector
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic

noncomputable section
open scoped BigOperators
namespace UniformPolicy

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

def productMass (p : I → J → ℝ) (w : I → J) : ℝ := ∏ i,p i (w i)

theorem productMass_sum (p : I → J → ℝ) (hp : ∀ i,(∑ j,p i j)=1) :
    (∑ w,productMass p w)=1 := by
  unfold productMass
  rw [← Fintype.prod_sum]
  simp_rw [hp,Finset.prod_const_one]

omit [Fintype J] [DecidableEq I] in
theorem productMass_nonneg (p : I → J → ℝ) (hp : ∀ i j, 0 ≤ p i j) (w : I → J) :
    0 ≤ productMass p w := Finset.prod_nonneg (fun i _ => hp i (w i))

theorem productMass_marginal (p : I → J → ℝ) (hp : ∀ i,(∑ j,p i j)=1)
    (i : I) (g : J → ℝ) :
    (∑ w,productMass p w*g (w i)) = ∑ j,p i j*g j := by
  let q : I → J → ℝ := fun k j => if k=i then p k j*g j else p k j
  have hcol (w : I → J) : productMass p w*g (w i) = ∏ k,q k (w k) := by
    rw [← Finset.mul_prod_erase _ (fun k => q k (w k)) (Finset.mem_univ i)]
    unfold productMass
    rw [← Finset.mul_prod_erase _ (fun k => p k (w k)) (Finset.mem_univ i)]
    have hrest : (∏ k ∈ Finset.univ.erase i,q k (w k)) =
        ∏ k ∈ Finset.univ.erase i,p k (w k) := by
      apply Finset.prod_congr rfl
      intro k hk
      exact if_neg (Finset.ne_of_mem_erase hk)
    rw [hrest]
    simp [q]
    ring
  simp_rw [hcol]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase _ (fun k => ∑ j,q k j) (Finset.mem_univ i)]
  have hrest : (∏ k ∈ Finset.univ.erase i,∑ j,q k j) = 1 := by
    apply Finset.prod_eq_one
    intro k hk
    simp [q, Finset.ne_of_mem_erase hk,hp]
  rw [hrest,mul_one]
  simp [q]

theorem signAvg_map_generic {X Y : Type*} (flip : X → X) (flop : Y → Y)
    (xs : List X) (sel : X → Y) (h : ∀ x, sel (flip x) = flop (sel x))
    (f : List Y → ℝ) :
    signAvg flip xs (fun ys => f (ys.map sel)) = signAvg flop (xs.map sel) f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
      simp only [signAvg,List.map_cons,h]
      rw [ih (fun ys => f (sel x::ys)), ih (fun ys => f (flop (sel x)::ys))]

section Variation
variable {M : ℕ}

abbrev SignedRow (I : Type*) := I × ℝ

def flipRow (x : SignedRow I) : SignedRow I := (x.1,-x.2)

def totalVariation (d : Fin (M+1) → ℝ) : ℝ := ∑ j,|d j|

theorem totalVariation_nonneg (d : Fin (M+1) → ℝ) : 0 ≤ totalVariation d :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem entry_zero_of_zero (d : Fin (M+1) → ℝ) (h : totalVariation d=0) (j) : d j=0 := by
  have hv : |d j| ≤ totalVariation d :=
    Finset.single_le_sum (fun k _ => abs_nonneg (d k)) (Finset.mem_univ j)
  exact abs_eq_zero.mp (le_antisymm (by rwa [h] at hv) (abs_nonneg _))

def chooserMass (d : Fin (M+1) → ℝ) (j : Fin (M+1)) : ℝ :=
  if totalVariation d=0 then (if j=0 then 1 else 0)
  else |d j|/totalVariation d

def amplitude (d : Fin (M+1) → ℝ) (j : Fin (M+1)) : ℝ :=
  if 0 ≤ d j then totalVariation d else -totalVariation d

theorem amplitude_sq (d : Fin (M+1) → ℝ) (j) : (amplitude d j)^2 = (totalVariation d)^2 := by
  unfold amplitude
  split <;> simp [neg_sq]

theorem chooserMass_nonneg (d : Fin (M+1) → ℝ) (j) : 0 ≤ chooserMass d j := by
  unfold chooserMass
  split
  · split <;> norm_num
  · exact div_nonneg (abs_nonneg _) (totalVariation_nonneg _)

theorem chooserMass_sum (d : Fin (M+1) → ℝ) : (∑ j,chooserMass d j)=1 := by
  unfold chooserMass
  by_cases hz : totalVariation d=0
  · simp [hz,Finset.sum_ite_eq']
  · simp only [hz,if_false,div_eq_mul_inv, ← Finset.sum_mul]
    change totalVariation d*(totalVariation d)⁻¹=1
    exact mul_inv_cancel₀ hz

theorem chooserMass_amp (d : Fin (M+1) → ℝ) (j) :
    chooserMass d j*amplitude d j=d j := by
  by_cases hz : totalVariation d=0
  · have hd := entry_zero_of_zero d hz j
    simp [chooserMass,amplitude,hz,hd]
  · by_cases he : 0 ≤ d j
    · simp [chooserMass,amplitude,hz,he,abs_of_nonneg he]
    · have hl : d j ≤ 0 := le_of_not_ge he
      simp [chooserMass,amplitude,hz,he,abs_of_nonpos hl]

def selectRows (d : I → Fin (M+1) → ℝ) (r : SignedRow I) (w : I → Fin (M+1)) : Jump :=
  ((w r.1).val, r.2*amplitude (d r.1) (w r.1))

def curveValue (d : I → Fin (M+1) → ℝ) (rs : List (SignedRow I)) (t : ℕ) : ℝ :=
  (rs.map fun r => r.2 * ∑ j : Fin (M+1), if j.val≤t then d r.1 j else 0).sum

theorem selector_value (d : I → Fin (M+1) → ℝ) (rs : List (SignedRow I)) (t : ℕ) :
    (∑ w,productMass (fun i => chooserMass (d i)) w *
        massAt (rs.map (fun r => selectRows d r w)) t) = curveValue d rs t := by
  let p : I → Fin (M+1) → ℝ := fun i => chooserMass (d i)
  change (∑ w,productMass p w*massAt (rs.map (fun r => selectRows d r w)) t) = _
  have hp (i : I) : (∑ j,p i j)=1 := chooserMass_sum _
  induction rs with
  | nil => simp [massAt,curveValue]
  | cons r rs ih =>
      change (∑ w,productMass p w * massAt ((r::rs).map (fun r => selectRows d r w)) t) =
        (r.2 * ∑ j : Fin (M+1), if j.val ≤ t then d r.1 j else 0) + curveValue d rs t
      have h (w : I → Fin (M+1)) : massAt ((r::rs).map (fun r => selectRows d r w)) t =
          (if (w r.1).val ≤ t then r.2*amplitude (d r.1) (w r.1) else 0) +
            massAt (rs.map (fun r => selectRows d r w)) t := rfl
      simp only [h,mul_add,Finset.sum_add_distrib]
      rw [ih]
      congr 1
      rw [productMass_marginal p hp r.1 (fun j => if j.val≤t then r.2*amplitude (d r.1) j else 0)]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j.val ≤ t
      · simp only [if_pos h]
        rw [mul_left_comm,show p r.1 j*amplitude (d r.1) j=d r.1 j from chooserMass_amp ..]
      · simp [h]

def variationPeak (d : I → Fin (M+1) → ℝ) (rs : List (SignedRow I)) : ℝ :=
  (Finset.range (M+1)).sup' ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
     (fun t => curveValue d rs t ^ 2)

/-- Rademacher maximum for cumulative signed increment rows. Counts the first entry as a jump
at zero, so the norm of a row is its initial absolute value plus its subsequent variation. -/
theorem grid_free_variation (d : I → Fin (M+1) → ℝ) (rs : List (SignedRow I)) :
    signAvg flipRow rs (variationPeak d) ≤
      4*(rs.map fun r => (r.2*totalVariation (d r.1))^2).sum := by
  let p : (I → Fin (M+1)) → ℝ := productMass (fun i => chooserMass (d i))
  have hp (w) : 0 ≤ p w := productMass_nonneg _ (fun i j => chooserMass_nonneg (d i) j) w
  have hn : (∑ w,p w)=1 := productMass_sum _ (fun i => chooserMass_sum (d i))
  have he (ls : List (SignedRow I)) : variationPeak d ls =
      curvePeak p (ls.map (selectRows d)) M := by
    unfold variationPeak curvePeak
    congr 1
    funext t
    simp only [List.map_map,Function.comp_def,p,selector_value d ls t]
  have hflip (r : SignedRow I) : selectRows d (flipRow r) = flipProfile (selectRows d r) := by
    funext w
    simp [selectRows,flipRow,flipProfile,flipJump]
  rw [show variationPeak d = (fun g => curvePeak p (g.map (selectRows d)) M) from funext he]
  rw [signAvg_map_generic flipRow flipProfile rs (selectRows d) hflip (fun p' => curvePeak p p' M)]
  apply (grid_free_selector p hp hn (rs.map (selectRows d)) M).trans
  have hsq (w : I → Fin (M+1)) :
      ((rs.map (selectRows d)).map fun g => (g w).2^2).sum =
        (rs.map fun r => (r.2*totalVariation (d r.1))^2).sum := by
    rw [List.map_map]
    have hf : (fun g => (g w).2^2) ∘ selectRows d =
        fun r => (r.2*totalVariation (d r.1))^2 := by
      funext r
      change (r.2*amplitude (d r.1) (w r.1))^2 = _
      simp only [mul_pow, amplitude_sq]
    rw [hf]
  simp_rw [hsq, ← Finset.sum_mul,hn,one_mul]
  exact le_rfl

end Variation
end UniformPolicy
#print axioms UniformPolicy.grid_free_variation

