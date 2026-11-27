import PhasePolesTail
import Mathlib.Tactic.LinearCombination

open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace FlintHills

theorem two_phase_poles_rational {a β : ℝ} {n m : ℕ} (hn : n≠m)
    (h₁ : Real.sin (Real.pi*((n:ℝ)*a-β))=0)
    (h₂ : Real.sin (Real.pi*((m:ℝ)*a-β))=0) : ¬ Irrational β := by
  obtain ⟨r,hr⟩ := zeroPhase_iff.mp h₁
  obtain ⟨s,hs⟩ := zeroPhase_iff.mp h₂
  intro hi
  rw [irrational_iff_ne_rational] at hi
  apply hi ((m:ℤ)*r-(n:ℤ)*s) ((n:ℤ)-(m:ℤ))
  push_cast
  have hnm : (n:ℝ)≠(m:ℝ) := by exact_mod_cast hn
  apply (eq_div_iff (sub_ne_zero.mpr hnm)).2
  linear_combination (m:ℝ)*hr - (n:ℝ)*hs

theorem distinct_phase_poles {β : ℝ} (hb : Irrational β) {x : ℝ} {n m : ℕ}
    (h₁ : Real.sin (Real.pi*((n:ℝ)*x-β))=0)
    (h₂ : Real.sin (Real.pi*((m:ℝ)*x-β))=0) : n=m := by
  by_contra h
  exact two_phase_poles_rational h h₁ h₂ hb

theorem grid_phase_zero (β : ℝ) (n : ℕ) (hn : 0<n) (j : ℕ) :
    Real.sin (Real.pi*((n:ℝ)*(((j:ℝ)+β)/(n:ℝ))-β))=0 := by
  apply zeroPhase_iff.mpr
  refine ⟨j,?_⟩
  push_cast
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mul_div_cancel₀ _ hn']
  ring


open scoped ENNReal
theorem single_phaseCoefficient {β : ℝ} (hβ : Irrational β)
    (s t : ℝ) {N k : ℕ} (hk : k<N) (j : ℕ) :
    phasePrefixCoefficient β s t N (((j:ℝ)+β)/((k+1:ℕ):ℝ)) =
      (((k+1:ℕ):ℝ)^(-s)) * (Real.pi*((k+1:ℕ):ℝ))^(-t) := by
  classical
  unfold phasePrefixCoefficient
  rw [Finset.sum_eq_single k]
  · rw [if_pos (grid_phase_zero _ _ (Nat.succ_pos _) _)]
  · intro m hm hmk
    apply if_neg
    intro hz
    have he := distinct_phase_poles hβ hz (grid_phase_zero β _ (Nat.succ_pos k) j)
    omega
  · intro hn
    exact (hn (Finset.mem_range.mpr hk)).elim

theorem phase_side_two {a : ℝ} (ha : a∈Ioo (0:ℝ) 1) : poleSides a = 2 := by
  have h0 : a≠0 := ne_of_gt ha.1
  have h1 : a≠1 := ne_of_lt ha.2
  simp [poleSides,h0,h1]

theorem irr_phase_prefixConstant {β s t : ℝ} (hb : β∈Ioo (0:ℝ) 1)
    (hβ : Irrational β) (ht : 0<t) (N : ℕ) :
    (∑ a∈phasePoles β N, poleSides a * (phasePrefixCoefficient β s t N a)^(1/t)) =
      ∑ k∈Finset.range N, (2/Real.pi)*((k+1:ℕ):ℝ)^(-s/t) := by
  classical
  have hd : ((Finset.range N : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun k =>
      (Finset.range (k+1)).image fun j : ℕ => ((j:ℝ)+β)/((k+1:ℕ):ℝ)) := by
    intro i hi k hk hi'
    refine Finset.disjoint_left.mpr ?_
    intro a ha hka
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,_,he⟩ := Finset.mem_image.mp hka
    have hz := grid_phase_zero β _ (Nat.succ_pos k) v
    rw [he] at hz
    have h := distinct_phase_poles hβ (grid_phase_zero β _ (Nat.succ_pos i) u) hz
    omega
  unfold phasePoles
  rw [Finset.sum_biUnion hd]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k<N := Finset.mem_range.mp hk
  have hK : (0:ℝ)<((k+1:ℕ):ℝ) := by positivity
  rw [Finset.sum_image]
  · calc
      _ = ∑ j∈Finset.range (k+1), 2 *
          ((((k+1:ℕ):ℝ)^(-s))*(Real.pi*((k+1:ℕ):ℝ))^(-t))^(1/t) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [single_phaseCoefficient hβ s t hk' j]
        have hmem : ((j:ℝ)+β)/((k+1:ℕ):ℝ)∈phasePoles β N := by
          unfold phasePoles
          exact Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_image_of_mem _ hj⟩
        rw [phase_side_two (phasePoles_subset hb N hmem)]
      _ = _ := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        rw [Real.mul_rpow (Real.rpow_nonneg hK.le _) (Real.rpow_nonneg (mul_nonneg Real.pi_pos.le hK.le) _),
          ← Real.rpow_mul hK.le, ← Real.rpow_mul (mul_nonneg Real.pi_pos.le hK.le),
          show -t*(1/t)= -1 by field_simp, Real.rpow_neg_one, show -s*(1/t)= -s/t by ring]
        field_simp [Real.pi_ne_zero,hK.ne'] <;> ring
  · intro a ha b hb he
    have hh := congrArg (fun x : ℝ => x * ((k+1:ℕ):ℝ)) he
    simp only [div_mul_cancel₀ _ hK.ne',add_left_inj] at hh
    exact_mod_cast hh

#print axioms distinct_phase_poles
#print axioms irr_phase_prefixConstant
end FlintHills
