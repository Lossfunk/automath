import BinaryStar
import BinaryCurve

open Finset
open scoped BigOperators
namespace Unshardable

lemma bit_add_self : ∀ x : Bit, x+x=0 := by decide

lemma star_add {k : ℕ} (x y : Fin k→Bit) (v : Store k) :
    star (x+y) v=star x v+star y v := by
  cases v <;> simp [star,Pi.add_apply,Finset.sum_add_distrib] <;> ac_rfl

lemma undetermined_star_kernel {k : ℕ} (T : Finset (Store k)) (i : Fin k) :
    ¬Determines star T i ↔ ∃ x : Fin k→Bit, x i=1 ∧ ∀ v∈T, star x v=0 := by
  classical
  constructor
  · intro h
    unfold Determines at h
    push_neg at h
    obtain ⟨x,y,he,hn⟩ := h
    refine ⟨x+y,?_ ,?_⟩
    · change x i+y i=1
      rcases bit_eq_zero_or_one (x i) with hx|hx <;>
        rcases bit_eq_zero_or_one (y i) with hy|hy <;> simp_all
    · intro v hv
      rw [star_add,he v hv,bit_add_self]
  · rintro ⟨x,hx,he⟩ h
    have H := h x 0 (fun v hv => (he v hv).trans (star_zero v).symm)
    simp [hx] at H

theorem binary_star_gap (k : ℕ) (hk : 3≤k) : GapAt (star (k:=k)) 2 := by
  classical
  intro T hT
  have hTk : (determined star T).card<k := by simpa using hT
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_not_mem_of_card_lt_card
    (show (determined star T).card < (univ : Finset (Fin k)).card by simpa)
  have hni : ¬Determines star T i := fun h => hi ((mem_determined star T i).mpr h)
  obtain ⟨x,hx,hxz⟩ := (undetermined_star_kernel _ _).mp hni
  by_cases hother : ∃ j : Fin k, j≠i ∧ x j=1
  · obtain ⟨j,hj,hxj⟩ := hother
    have hj' : j∉determined star T := fun h =>
      (undetermined_star_kernel _ _).mpr ⟨x,hxj,hxz⟩ ((mem_determined star T j).mp h)
    have hsub : ({i,j} : Finset (Fin k)) ⊆ Finset.univ\determined star T := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl|hv'
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩
      · have : v=j := Finset.mem_singleton.mp hv'
        subst v
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj'⟩
    have H := Finset.card_le_card hsub
    simpa [Finset.card_pair (Ne.symm hj),Finset.card_sdiff (Finset.subset_univ _)] using H
  · have he : x=Pi.single i (1:Bit) := by
      funext j
      by_cases h : j=i
      · subst j; simp [hx]
      · rcases bit_eq_zero_or_one (x j) with hj|hj
        · simp [hj,Pi.single_eq_of_ne h]
        · exact (hother ⟨j,h,hj⟩).elim
    have hs : T ⊆ {some i} := by
      intro v hv
      rw [he] at hxz
      have H := hxz v hv
      cases v with
      | none => simp [star,single_sum] at H
      | some j =>
        by_cases hb : j=i
        · simp [hb]
        · simp [star,single_sum,Pi.single_eq_of_ne hb] at H
    have hTc : T.card≤1 := (Finset.card_le_card hs).trans (by simp)
    have hD : (determined star T).card=0 := by
      by_cases hb : 0<T.card
      · have h := binary_star_survival_upper k hk T hb (by omega)
        omega
      · have h := determined_card_le (star (k:=k)) T (by simp [ZMod.card])
        omega
    simp [hD]
    omega

/-- One redundant bit is enough to reach the universal optimum curve,
for all k ≥ 3, without a large-alphabet assumption. -/
theorem binary_one_extra_curve (k : ℕ) (hk : 3≤k) :
    LocalityTwo (star (k:=k)) ∧ GapAt (star (k:=k)) 2 ∧
      ∀ t : ℕ, 0<t → t<k →
        (∀ T : Finset (Store k), T.card=t → (determined star T).card+1≤t) ∧
        (∃ T : Finset (Store k), T.card=t ∧ (determined star T).card+1=t) := by
  refine ⟨star_local k,binary_star_gap k hk,?_⟩
  intro t ht htk
  have hf (T : Finset (Store k)) (hT : T.card=t) : (determined star T).card+1≤t := by
    rw [← hT]
    exact binary_star_survival_upper k hk T (by omega) (by omega)
  refine ⟨hf,?_⟩
  obtain ⟨T,hT,h⟩ := locality_two_survival_witness (star (k:=k)) (by simp [ZMod.card])
    (star_local k) t 1 (by omega) (by simp) (by
      have ht' : t≤k+1 := by omega
      simpa [balancedTop,show k+1-k=1 by omega,Nat.mod_one,_root_.min_zero] using ht')
  exact ⟨T,hT,le_antisymm (hf T hT) h⟩

#print axioms binary_star_gap
#print axioms binary_one_extra_curve
end Unshardable
