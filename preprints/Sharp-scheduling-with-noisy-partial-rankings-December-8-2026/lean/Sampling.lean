import Finish
import Mathlib.Data.Finset.Powerset

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer

variable {α : Type} [DecidableEq α]

lemma avoiding (s : Finset α) (j : α) (B : ℕ) :
    (s.powersetCard B).filter (fun I => j ∉ I) = (s.erase j).powersetCard B := by
  ext I
  simp only [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨hs,hc⟩,hj⟩
    exact ⟨fun x hx => mem_erase.mpr ⟨fun h => hj (h ▸ hx),hs hx⟩,hc⟩
  · rintro ⟨hs,hc⟩
    exact ⟨⟨fun x hx => (mem_erase.mp (hs hx)).2,hc⟩,
      fun hj => (mem_erase.mp (hs hj)).1 rfl⟩

lemma insert_image {s : Finset α} {j : α} (hj : j ∈ s) (B : ℕ) :
    ((s.erase j).powersetCard B).image (insert j) =
      (s.powersetCard (B+1)).filter (fun T => j ∈ T) := by
  ext T
  simp only [mem_image, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨I, ⟨hi,hc⟩, rfl⟩
    have hn : j ∉ I := fun hm => (mem_erase.mp (hi hm)).1 rfl
    exact ⟨⟨insert_subset hj (fun x hx => (mem_erase.mp (hi hx)).2),
      by rw [card_insert_of_not_mem hn,hc]⟩,mem_insert_self _ _⟩
  · rintro ⟨⟨hs,hc⟩,hm⟩
    refine ⟨T.erase j, ⟨?_,?_⟩, insert_erase hm⟩
    · intro x hx
      exact mem_erase.mpr ⟨(mem_erase.mp hx).1,hs (mem_erase.mp hx).2⟩
    · rw [card_erase_of_mem hm,hc]
      omega

lemma insert_inj {s : Finset α} {j : α} {B : ℕ} :
    (↑((s.erase j).powersetCard B) : Set (Finset α)).InjOn (insert j) := by
  intro I hi J hj h
  have hnI : j ∉ I := fun hx => (mem_erase.mp ((mem_powersetCard.mp hi).1 hx)).1 rfl
  have hnJ : j ∉ J := fun hx => (mem_erase.mp ((mem_powersetCard.mp hj).1 hx)).1 rfl
  have he := congrArg (fun T : Finset α => T.erase j) h
  change (insert j I).erase j = (insert j J).erase j at he
  rwa [erase_insert hnI, erase_insert hnJ] at he

theorem deletion_double_count (s : Finset α) (B : ℕ) (f : Finset α → α → ℝ) :
    (∑ I ∈ s.powersetCard B, ∑ j ∈ s \ I, f (insert j I) j) =
      ∑ T ∈ s.powersetCard (B+1), ∑ j ∈ T, f T j := by
  have hleft : (∑ I ∈ s.powersetCard B, ∑ j ∈ s \ I, f (insert j I) j) =
      ∑ j ∈ s, ∑ I ∈ (s.erase j).powersetCard B, f (insert j I) j := by
    calc
      _ = ∑ I ∈ s.powersetCard B, ∑ j ∈ s,
        if j ∉ I then f (insert j I) j else 0 := by
        apply sum_congr rfl
        intro I _
        rw [← sum_filter]
        congr 1
        ext j
        simp [and_comm]
      _ = ∑ j ∈ s, ∑ I ∈ (s.erase j).powersetCard B, f (insert j I) j := by
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        rw [← sum_filter, avoiding]
  have hright : (∑ T ∈ s.powersetCard (B+1), ∑ j ∈ T, f T j) =
      ∑ j ∈ s, ∑ T ∈ (s.powersetCard (B+1)).filter (fun T => j ∈ T), f T j := by
    calc
      _ = ∑ T ∈ s.powersetCard (B+1), ∑ j ∈ s, if j ∈ T then f T j else 0 := by
        apply sum_congr rfl
        intro T hT
        rw [← sum_filter]
        congr 1
        ext j
        have hsub := (mem_powersetCard.mp hT).1
        exact ⟨fun hj => mem_filter.mpr ⟨hsub hj,hj⟩, fun hj => (mem_filter.mp hj).2⟩
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        rw [sum_filter]
  rw [hleft, hright]
  apply sum_congr rfl
  intro j hj
  rw [← insert_image hj, sum_image insert_inj]

theorem one_member_count {s : Finset α} {j : α} (hj : j ∈ s) (B : ℕ) :
    ((s.powersetCard (B+1)).filter (fun T => j ∈ T)).card = (s.card-1).choose B := by
  rw [← insert_image hj, card_image_of_injOn insert_inj, card_powersetCard, card_erase_of_mem hj]

theorem two_members_count {s : Finset α} {j k : α} (hj : j ∈ s) (hk : k ∈ s)
    (hne : j ≠ k) (B : ℕ) :
    ((s.powersetCard (B+2)).filter (fun T => j ∈ T ∧ k ∈ T)).card =
      (s.card-2).choose B := by
  have h : (s.powersetCard (B+2)).filter (fun T => j ∈ T ∧ k ∈ T) =
      (((s.erase j).powersetCard (B+1)).filter (fun I => k ∈ I)).image (insert j) := by
    rw [← filter_filter, ← show B+2 = (B+1)+1 by omega, ← insert_image hj, filter_image]
    congr 1
    ext I
    simp [Ne.symm hne]
  rw [h, card_image_of_injOn (insert_inj.mono (fun I hi => (mem_filter.mp hi).1)),
    one_member_count (show k ∈ s.erase j from mem_erase.mpr ⟨Ne.symm hne,hk⟩),
    card_erase_of_mem hj]
  congr 1

#print axioms deletion_double_count
#print axioms one_member_count
#print axioms two_members_count
end RankTransfer
