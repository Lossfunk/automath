import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Finset
open scoped BigOperators
noncomputable section
namespace AutoMath.PassivePaging

def weight (c r : ℕ) : ℝ := Nat.log 2 (r/c)
def potential (c : ℕ) (holes : Finset ℕ) : ℝ := ∑ r ∈ holes, weight c r

lemma wt_nonneg (c r : ℕ) : 0 ≤ weight c r := by unfold weight; positivity
lemma wt_mono (c : ℕ) : Monotone (weight c) := by
  intro r s h
  unfold weight
  exact_mod_cast Nat.log_mono_right (Nat.div_le_div_right h)

lemma wt_half {c r q : ℕ} (hc : 0<c) (hr : 4*c≤r) (hq : q≤r/2) :
    weight c q+1≤weight c r := by
  have hy : 2≤r/c := (Nat.le_div_iff_mul_le hc).2 (by omega)
  have hz : q/c≤(r/c)/2 := by
    have h0 := Nat.div_le_div_right (c := c) hq
    rwa [Nat.div_div_eq_div_mul,Nat.mul_comm 2 c,←Nat.div_div_eq_div_mul] at h0
  have he := Nat.log_mono_right (b := 2) hz
  have hf := Nat.log_of_one_lt_of_le (by decide : 1<2) hy
  unfold weight
  exact_mod_cast (show Nat.log 2 (q/c)+1≤Nat.log 2 (r/c) by omega)

def candidates (r : ℕ) (H : Finset ℕ) := range r \ H
def lowCandidates (r : ℕ) (H : Finset ℕ) := range ((r+1)/2) \ H

lemma low_subset (r : ℕ) (H : Finset ℕ) : lowCandidates r H⊆candidates r H := by
  intro v hv
  have hh := mem_range.mp (mem_sdiff.mp hv).1
  exact mem_sdiff.mpr ⟨mem_range.mpr (by omega),(mem_sdiff.mp hv).2⟩

lemma low_fraction {c r : ℕ} {H : Finset ℕ} (hc : H.card≤c) (hr : 4*c≤r) :
    (candidates r H).card ≤ 4*(lowCandidates r H).card := by
  have hL := card_le_card (show candidates r H ⊆ range r from sdiff_subset)
  rw [card_range] at hL
  have h := card_sdiff_add_card_inter (range ((r+1)/2)) H
  have he := card_le_card (inter_subset_right (s₁:=range ((r+1)/2)) (s₂:=H))
  rw [card_range] at h
  change (lowCandidates r H).card + ((range ((r+1)/2))∩H).card=(r+1)/2 at h
  omega

lemma candidates_pos {c r : ℕ} {H : Finset ℕ} (hc : H.card≤c) (hr : c<r) :
    0<(candidates r H).card := by
  have h := card_sdiff_add_card_inter (range r) H
  have he := card_le_card (inter_subset_right (s₁:=range r) (s₂:=H))
  rw [card_range] at h
  change 0 < (range r \ H).card
  omega

lemma plain_candidate_avg {c r : ℕ} {H : Finset ℕ} (he : 0<(candidates r H).card) :
    (∑ q ∈ candidates r H, weight c q)/((candidates r H).card:ℝ)≤weight c r := by
  have hd : (0:ℝ)<(candidates r H).card := by exact_mod_cast he
  apply (div_le_iff₀ hd).2
  calc
    _ ≤ ∑ _ ∈ candidates r H, weight c r := by
      apply sum_le_sum
      intro i hi
      apply wt_mono
      exact (mem_range.mp (mem_sdiff.mp hi).1).le
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

theorem stale_candidate_avg {c r : ℕ} {H : Finset ℕ} (hc : 0<c) (hr : 4*c≤r) (hH : H.card≤c) :
    (∑ q ∈ candidates r H, weight c q)/((candidates r H).card:ℝ)+1/4 ≤ weight c r := by
  let S := candidates r H
  let L := lowCandidates r H
  have hp : (0:ℝ)<S.card := by exact_mod_cast candidates_pos hH (by omega : c<r)
  have hf : (S.card:ℝ)≤4*(L.card:ℝ) := by exact_mod_cast low_fraction hH hr
  have hx : (∑ q ∈ S, (weight c q+(if q∈L then (1:ℝ) else 0))) ≤ ∑ _ ∈ S, weight c r := by
    apply sum_le_sum
    intro q hq
    by_cases hqL : q∈L
    · rw [if_pos hqL]
      have hs := mem_range.mp (mem_sdiff.mp hqL).1
      exact wt_half hc hr (by omega)
    · rw [if_neg hqL,add_zero]
      exact wt_mono c (mem_range.mp (mem_sdiff.mp hq).1).le
  have hfilter : S.filter (fun q => q∈L) = L := by
    ext q
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun hq => low_subset r H hq)
  rw [sum_add_distrib,←sum_filter,hfilter] at hx
  simp only [sum_const,nsmul_eq_mul,mul_one] at hx
  have hbound : (∑ q ∈ S, weight c q)/((S.card:ℝ)) ≤ weight c r-(1/4:ℝ) := by
    apply (div_le_iff₀ hp).2
    nlinarith
  linarith

#print axioms stale_candidate_avg
end AutoMath.PassivePaging

