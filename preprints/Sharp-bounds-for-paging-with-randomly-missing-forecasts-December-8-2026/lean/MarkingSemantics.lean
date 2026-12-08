import PhaseTrace

open Finset
open scoped BigOperators
noncomputable section
namespace AutoMath.PassivePaging

theorem clean_removes_victim (r q : ℕ) (H : Finset ℕ) :
    candidates r (insert q H) = (candidates r H).erase q := by
  ext j
  simp only [candidates,mem_sdiff,mem_insert,mem_erase]
  tauto

theorem old_hit_marks_page {r : ℕ} {H : Finset ℕ} (hmiss : r-1∉H) :
    candidates (r-1) H = (candidates r H).erase (r-1) := by
  ext j
  simp only [candidates,mem_sdiff,mem_range,mem_erase]
  constructor
  · rintro ⟨hh,hn⟩
    exact ⟨by omega,by omega,hn⟩
  · rintro ⟨he,hj,hn⟩
    exact ⟨by omega,hn⟩

theorem stale_transfers_hole {r q : ℕ} {H : Finset ℕ} (hh : r-1∈H) :
    candidates (r-1) (insert q (H.erase (r-1))) = (candidates r H).erase q := by
  ext j
  simp only [candidates,mem_sdiff,mem_range,mem_insert,mem_erase]
  constructor
  · rintro ⟨hr,h⟩
    refine ⟨fun he=>h (Or.inl he),by omega,?_⟩
    intro hj
    exact h (Or.inr ⟨by omega,hj⟩)
  · rintro ⟨hq,hr,hH⟩
    have he : j≠r-1 := fun he=>hH (he ▸ hh)
    exact ⟨by omega,fun h=>h.elim hq (fun hj=>hH hj.2)⟩

-- A decreasing key is a ranked representation of the true next use.
-- This proves that the greedy coded-victim rule is just farthest *available*
-- next-use advice, not access to missing advice. The fallback is arbitrary.
theorem greedy_uses_only_advice (F : Fallback) (r : ℕ) (H A : Finset ℕ) (key : ℕ → ℕ)
    (hk : Antitone key) (hs : (candidates r H∩A).Nonempty) :
    greedy F r H A∈candidates r H∩A ∧
      ∀ j∈candidates r H∩A, key j≤key (greedy F r H A) := by
  unfold greedy
  rw [dif_pos hs]
  exact ⟨min'_mem _ _,fun j hj=>hk (min'_le _ _ hj)⟩

theorem choice_without_advice (F : Fallback) (r : ℕ) (H A : Finset ℕ)
    (hs : ¬(candidates r H∩A).Nonempty) :
    greedy F r H A=F.select (candidates r H) := by simp [greedy,hs]

#print axioms greedy_uses_only_advice
#print axioms stale_transfers_hole
end AutoMath.PassivePaging
