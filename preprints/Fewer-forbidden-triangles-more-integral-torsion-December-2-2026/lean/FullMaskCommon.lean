import BitFaces
noncomputable section

namespace BitFaces

theorem listed (n s : ℕ) :
    ((List.range n).filter (fun i => s.testBit i)).toFinset = decode n s := by
  ext i
  simp [decode]

theorem decode_powers (n : ℕ) (ls : List ℕ) (hl : ls.Nodup) (hn : ∀ k ∈ ls,k<n) :
    decode n (powSum ls) = ls.toFinset := by
  ext i
  simp only [decode,Finset.mem_filter,Finset.mem_range,powSum_bits ls hl i,List.mem_toFinset]
  exact ⟨fun h => h.2,fun h => ⟨hn i h,h⟩⟩

theorem list_inj_on {f : ℕ→ℕ} {N : ℕ}
    (hd : ((List.range N).map f).Nodup) :
    ∀ i j, i<N → j<N → f i=f j → i=j := by
  intro i j hi hj h
  by_contra ne
  have hw := List.pairwise_iff_getElem.mp hd
  rcases lt_or_gt_of_ne ne with lt|lt
  · have h₀ := hw i j (by simpa using hi) (by simpa using hj) lt
    exact h₀ (by simpa using h)
  · have h₀ := hw j i (by simpa using hj) (by simpa using hi) lt
    exact h₀ (by simpa using h.symm)

end BitFaces

