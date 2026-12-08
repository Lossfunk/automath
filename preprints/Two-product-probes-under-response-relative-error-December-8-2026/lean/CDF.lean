import Sharp

open scoped BigOperators
namespace RelativeProbe

noncomputable def prefixCut (M : ℕ) (p : ℕ → ℝ) (j : ℕ) : ℕ :=
  ⌊(M:ℝ)*∑ i ∈ Finset.range j, p i⌋₊

noncomputable def prefixSlots (M : ℕ) (p : ℕ → ℝ) (j : ℕ) : Finset ℕ :=
  Finset.Ico (prefixCut M p j) (prefixCut M p (j+1))

theorem prefixCut_mono (M : ℕ) (p : ℕ → ℝ) (hp : ∀ i,0≤p i) : Monotone (prefixCut M p) := by
  intro a b hab
  unfold prefixCut
  apply Nat.floor_mono
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hab))
    (fun i _ _ => hp i)

theorem prefix_mass_bound (M : ℕ) (p : ℕ → ℝ) (hp : ∀ i,0≤p i) (B : Finset ℕ) :
    (∑ i ∈ B, ((prefixSlots M p i).card : ℝ)) ≤
      (M:ℝ)*(∑ i ∈ B,p i)+B.card := by
  have hmono := prefixCut_mono M p hp
  calc
    _ ≤ ∑ i ∈ B, ((M:ℝ)*p i+1) := by
      apply Finset.sum_le_sum
      intro i _
      rw [prefixSlots,Nat.card_Ico,Nat.cast_sub (hmono (Nat.le_succ i))]
      have hprev := Nat.lt_floor_add_one ((M:ℝ)*∑ j ∈ Finset.range i,p j)
      have hsum : 0 ≤ ∑ j ∈ Finset.range (i+1), p j := Finset.sum_nonneg (fun j _ => hp j)
      have hnext := Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) hsum)
      change ((prefixCut M p (i+1):ℕ):ℝ) ≤ _ at hnext
      change _ < ((prefixCut M p i:ℕ):ℝ)+1 at hprev
      rw [Finset.sum_range_succ] at hnext
      nlinarith
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum]; simp

theorem prefix_counts_total (M N : ℕ) (p : ℕ → ℝ) (hp : ∀ i,0≤p i)
    (hn : ∑ i ∈ Finset.range N,p i=1) :
    ∑ i ∈ Finset.range N,(prefixSlots M p i).card = M := by
  have hh : ∀ n, ∑ i ∈ Finset.range n,(prefixSlots M p i).card = prefixCut M p n := by
    intro n
    induction n with
    | zero => simp [prefixCut]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih,prefixSlots,Nat.card_Ico,Nat.add_sub_of_le]
      exact prefixCut_mono M p hp (Nat.le_succ n)
  rw [hh,prefixCut,hn,mul_one,Nat.floor_natCast]

theorem prefix_slots_disjoint (M : ℕ) (p : ℕ → ℝ) (hp : ∀ i,0≤p i) {i j : ℕ}
    (h : i < j) : Disjoint (prefixSlots M p i) (prefixSlots M p j) := by
  rw [Finset.disjoint_left]
  intro z hzi hzj
  have hi := (Finset.mem_Ico.mp hzi).2
  have hj := (Finset.mem_Ico.mp hzj).1
  exact (not_lt_of_ge (le_trans (prefixCut_mono M p hp (Nat.succ_le_of_lt h)) hj)) hi

#print axioms prefix_mass_bound
#print axioms prefix_counts_total
#print axioms prefix_slots_disjoint
end RelativeProbe
