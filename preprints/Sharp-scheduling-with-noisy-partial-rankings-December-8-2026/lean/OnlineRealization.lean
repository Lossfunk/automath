import ActualClock

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.NoisyOrdinal

def weakCount (a : ℕ → ℝ) (z : ℝ) (i : ℕ) : ℕ :=
  ∑ k ∈ range i, if a k≤z then 1 else 0
def strictCount (a : ℕ → ℝ) (z : ℝ) (i : ℕ) : ℕ :=
  ∑ k ∈ range i, if a k<z then 1 else 0

structure IsObservedOrderStat (a : ℕ → ℝ) (i h : ℕ) (z : ℝ) : Prop where
  enough : h≤weakCount a z i
  fewer : strictCount a z i<h

theorem observed_unique {a : ℕ → ℝ} {i h : ℕ} {z z' : ℝ}
    (hz : IsObservedOrderStat a i h z) (hz' : IsObservedOrderStat a i h z') :
    z=z' := by
  have hc {z z' : ℝ} (hzz : z<z') : weakCount a z i≤strictCount a z' i := by
    unfold weakCount strictCount
    apply sum_le_sum
    intro k _
    by_cases h : a k≤z
    · simp [h,h.trans_lt hzz]
    · simp [h]
  rcases lt_trichotomy z z' with h|h|h
  · have hh := hz.enough.trans (hc h)
    exact False.elim ((not_lt_of_ge hh) hz'.fewer)
  · exact h
  · have hh := hz'.enough.trans (hc h)
    exact False.elim ((not_lt_of_ge hh) hz.fewer)

theorem observed_in_prefix {a : ℕ → ℝ} {i h : ℕ} {z : ℝ}
    (hz : IsObservedOrderStat a i h z) : ∃ j<i,a j=z := by
  classical
  by_contra! hh
  have he : weakCount a z i=strictCount a z i := by
    unfold weakCount strictCount
    apply sum_congr rfl
    intro j hj
    have hn := hh j (mem_range.mp hj)
    simp only [show a j≤z ↔ a j<z from ⟨fun h => lt_of_le_of_ne h hn, le_of_lt⟩]
  exact (not_lt_of_ge (he ▸ hz.enough)) hz.fewer

theorem quantile_value_realization {L i h : ℕ} (hh : 0<h) (hi : h≤i)
    (R : ℕ → ℕ) (hR : ∀ k<i,R k≤L)
    (v : ℕ → ℝ) (hv : Monotone v) :
    IsObservedOrderStat (fun j => v (R j)) i h (v (quantile L R i h)) := by
  let r := quantile L R i h
  have hq : h≤C (shorts R r) i := (mem_filter.mp (quantile_mem hi hR)).2
  constructor
  · apply hq.trans
    unfold C shorts weakCount
    apply sum_le_sum
    intro j _
    change (if decide (R j≤r) then 1 else 0)≤(if v (R j)≤v r then 1 else 0)
    by_cases h : R j≤r
    · have ht : v (R j)≤v r := hv h
      simp [h,ht]
    · simp [h]
  · by_cases h0 : r=0
    · have he : strictCount (fun j => v (R j)) (v r) i=0 := by
        unfold strictCount
        apply sum_eq_zero
        intro j _
        have ht : v r≤v (R j) := hv (by omega)
        simp [not_lt_of_ge ht]
      change strictCount (fun j => v (R j)) (v r) i<h
      rwa [he]
    · have hd : r-1<quantile L R i h := by change r-1<r; omega
      have hcut := (lt_quantile_iff hi hR).mp hd
      apply lt_of_le_of_lt _ hcut
      unfold strictCount C shorts
      apply sum_le_sum
      intro j _
      change (if v (R j)<v r then 1 else 0)≤(if decide (R j≤r-1) then 1 else 0)
      by_cases hq : v (R j)<v r
      · have hlt : R j<r := by
          by_contra! hbad
          exact (not_lt_of_ge (hv hbad)) hq
        have hr : R j≤r-1 := by omega
        simp [hq,hr]
      · simp [hq]

theorem same_values_through_prefix {L L' i h : ℕ} (hh : 0<h) (hi : h≤i)
    (R R' : ℕ → ℕ) (hR : ∀ k<i,R k≤L) (hR' : ∀ k<i,R' k≤L')
    (v v' : ℕ → ℝ) (hv : Monotone v) (hv' : Monotone v')
    (he : ∀ k<i, v (R k)=v' (R' k)) :
    v (quantile L R i h)=v' (quantile L' R' i h) := by
  have h := quantile_value_realization hh hi R hR v hv
  have h' := quantile_value_realization hh hi R' hR' v' hv'
  have hw (z : ℝ) : weakCount (fun j => v (R j)) z i=weakCount (fun j => v' (R' j)) z i := by
    unfold weakCount
    apply sum_congr rfl
    intro j hj
    simp only [he j (mem_range.mp hj)]
  have hs (z : ℝ) : strictCount (fun j => v (R j)) z i=strictCount (fun j => v' (R' j)) z i := by
    unfold strictCount
    apply sum_congr rfl
    intro j hj
    simp only [he j (mem_range.mp hj)]
  apply observed_unique h
  exact ⟨(hw _).symm ▸ h'.enough,(hs _).symm ▸ h'.fewer⟩

#print axioms quantile_value_realization
#print axioms same_values_through_prefix
end RankTransfer.NoisyOrdinal
