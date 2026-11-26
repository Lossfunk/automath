import CodeConverse
import Mathlib.Data.ZMod.Basic

open Finset
open scoped BigOperators
namespace Unshardable

abbrev Bit := ZMod 2
abbrev Store (k : ℕ) := Option (Fin k)

def star {k : ℕ} (x : Fin k→Bit) (v : Store k) : Bit :=
  (∑ i, x i) + match v with | none => 0 | some i => x i

lemma bit_eq_zero_or_one : ∀ x : Bit, x=0 ∨ x=1 := by decide

lemma star_local (k : ℕ) : LocalityTwo (star (k:=k)) := by
  intro i
  refine ⟨{none,some i},by simp [Finset.card_pair],?_⟩
  intro x y H
  have ha := H none (by simp)
  have hb := H (some i) (by simp)
  simp only [star,add_zero] at ha
  change (∑ j, x j)+x i=(∑ j, y j)+y i at hb
  rw [ha] at hb
  exact add_left_cancel hb

lemma star_zero {k : ℕ} (v : Store k) : star (0 : Fin k→Bit) v=0 := by
  cases v <;> simp [star]

lemma single_sum {k : ℕ} (i : Fin k) : (∑ j : Fin k, Pi.single i (1:Bit) j)=1 := by
  simp [Pi.single_apply,Finset.sum_ite_eq']

lemma pair_vary {k : ℕ} (T : Finset (Store k)) {i j : Fin k} (he : i≠j)
    (hi : some i∉T) (hj : some j∉T) : ¬Determines star T i := by
  classical
  let x : Fin k→Bit := (Pi.single i (1:Bit) : Fin k→Bit) + Pi.single j 1
  have hx : ∑ a, x a=0 := by
    simp only [x,Pi.add_apply,Finset.sum_add_distrib,single_sum]
    decide
  intro h
  have H := h x 0 (by
    intro v hv
    rw [star_zero]
    cases v with
    | none => simp [star,hx]
    | some u =>
      have hn1 : u≠i := fun h => hi (h ▸ hv)
      have hn2 : u≠j := fun h => hj (h ▸ hv)
      unfold star
      rw [hx]
      simp [x,Pi.single_eq_of_ne hn1,Pi.single_eq_of_ne hn2])
  simp [x,Pi.single_eq_of_ne he] at H

lemma hub_missing_vary {k : ℕ} (T : Finset (Store k)) (hh : none∉T)
    (j : Fin k) (hj : some j∉T) (i : Fin k) (hij : i≠j) :
    ¬Determines star T i := by
  let y : Fin k→Bit := fun _ => 1
  have helper (x : Fin k→Bit) (hx : ∑ a,x a=1) (ha : ∀ u : Fin k, u≠j → x u=1) :
      ∀ v∈T, star x v=star 0 v := by
    intro v hv
    rw [star_zero]
    cases v with
    | none => exact (hh hv).elim
    | some u =>
      have hn : u≠j := fun he => hj (he ▸ hv)
      unfold star
      rw [hx]
      change (1:Bit)+x u=0
      rw [ha u hn]
      decide
  intro h
  rcases bit_eq_zero_or_one (∑ a, y a) with hs|hs
  · let x := y+Pi.single j (1:Bit)
    have hsum : ∑ a,x a=1 := by
      simp [x,Pi.add_apply,Finset.sum_add_distrib,hs,single_sum]
    have hx : ∀ u : Fin k, u≠j → x u=1 := fun u hu => by simp [x,y,Pi.single_eq_of_ne hu]
    have H := h x 0 (helper x hsum hx)
    rw [hx i hij] at H
    exact one_ne_zero H
  · have H := h y 0 (helper y hs (by intro _ _; rfl))
    exact one_ne_zero H

def missingLeaves {k : ℕ} (T : Finset (Store k)) : Finset (Fin k) :=
  Finset.univ.filter (fun j => some j∉T)

lemma missingLeaves_size {k : ℕ} (T : Finset (Store k)) :
    k - T.card ≤ (missingLeaves T).card := by
  classical
  let P : Finset (Fin k) := (univ : Finset (Fin k))\missingLeaves T
  have h : P.card≤T.card := by
    rw [← Finset.card_image_of_injective P (Option.some_injective (Fin k))]
    apply Finset.card_le_card
    intro w hw
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
    simpa [missingLeaves] using (Finset.mem_sdiff.mp hj).2
  change ((univ : Finset (Fin k))\missingLeaves T).card≤T.card at h
  rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ,Fintype.card_fin] at h
  have hp := Finset.card_le_univ (missingLeaves T)
  rw [Fintype.card_fin] at hp
  omega

lemma missingLeaves_size_hub {k : ℕ} (T : Finset (Store k)) (hh : none∈T) :
    k+1 - T.card ≤ (missingLeaves T).card := by
  classical
  let P : Finset (Fin k) := (univ : Finset (Fin k))\missingLeaves T
  have h : (P.image Option.some).card≤(T.erase none).card := by
    apply Finset.card_le_card
    intro w hw
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
    apply Finset.mem_erase.mpr
    refine ⟨by simp,?_⟩
    simpa [missingLeaves] using (Finset.mem_sdiff.mp hj).2
  rw [Finset.card_image_of_injective _ (Option.some_injective (Fin k)), Finset.card_erase_of_mem hh] at h
  have hh' : P.card=k-(missingLeaves T).card := by
    simp [P,Finset.card_sdiff (Finset.subset_univ (missingLeaves T))]
  rw [hh'] at h
  have hpos : 0 < T.card := Finset.card_pos.mpr ⟨none,hh⟩
  have hp := Finset.card_le_univ (missingLeaves T)
  rw [Fintype.card_fin] at hp
  omega

theorem binary_star_survival_upper (k : ℕ) (hk : 3≤k) (T : Finset (Store k))
    (hne : 0<T.card) (hsmall : T.card<k) :
    (determined star T).card+1≤T.card := by
  classical
  by_cases hh : none∈T
  · have hs := missingLeaves_size_hub T hh
    have hsub : (determined star T).image Option.some ⊆ T.erase none := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      apply Finset.mem_erase.mpr
      refine ⟨by simp,?_⟩
      by_contra hn
      have hM : 2≤(missingLeaves T).card := by omega
      have hr : ((missingLeaves T).erase i).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_erase_of_mem (by simp [missingLeaves,hn])]
        omega
      obtain ⟨j,hj⟩ := hr
      obtain ⟨hji,hjt⟩ := Finset.mem_erase.mp hj
      have H := pair_vary T hji.symm hn (by simpa [missingLeaves] using hjt)
      exact H ((mem_determined star T i).mp hi)
    have H := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (Option.some_injective (Fin k)),Finset.card_erase_of_mem hh] at H
    omega
  · have hs := missingLeaves_size T
    have hM : (missingLeaves T).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j,hj⟩ := hM
    have hjt : some j∉T := by simpa [missingLeaves] using hj
    by_cases ht : T.card=1
    · have he : determined star T=∅ := by
        rw [Finset.eq_empty_iff_forall_not_mem]
        intro i hi
        have hM : 2≤(missingLeaves T).card := by omega
        have hr : ((missingLeaves T).erase i).Nonempty := by
          apply Finset.card_pos.mp
          by_cases hm : i∈missingLeaves T
          · rw [Finset.card_erase_of_mem hm]; omega
          · rw [Finset.erase_eq_of_not_mem hm]; omega
        obtain ⟨u,hu⟩ := hr
        obtain ⟨hui,hut⟩ := Finset.mem_erase.mp hu
        exact hub_missing_vary T hh u (by simpa [missingLeaves] using hut) i hui.symm
          ((mem_determined star T i).mp hi)
      simp [he,ht]
    · have hsub : determined star T ⊆ {j} := by
        intro i hi
        rw [Finset.mem_singleton]
        by_cases hne' : i=j
        · exact hne'
        exfalso
        exact hub_missing_vary T hh j hjt i hne' ((mem_determined star T i).mp hi)
      have H := Finset.card_le_card hsub
      rw [Finset.card_singleton] at H
      omega

#print axioms binary_star_survival_upper
end Unshardable
