import ClockLift

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.NoisyOrdinal

def qualifying (L : ℕ) (R : ℕ → ℕ) (i h : ℕ) :=
  (range (L+1)).filter (fun q => h≤C (shorts R q) i)

def quantile (L : ℕ) (R : ℕ → ℕ) (i h : ℕ) : ℕ :=
  if H : (qualifying L R i h).Nonempty then (qualifying L R i h).min' H else 0

lemma C_short_mono (R : ℕ → ℕ) (i : ℕ) : Monotone (fun q => C (shorts R q) i) := by
  intro q q' hq
  unfold C shorts
  apply sum_le_sum
  intro j _
  by_cases h : R j≤q
  · simp [h,h.trans hq]
  · simp [h]

lemma C_short_cap {R : ℕ → ℕ} {i L : ℕ} (hR : ∀ j<i, R j≤L) :
    C (shorts R L) i=i := by
  have h : (∑ j ∈ range i, if shorts R L j then (1:ℕ) else 0)=∑ _ ∈ range i, (1:ℕ) := by
    apply sum_congr rfl
    intro j hj
    simp [shorts,hR j (mem_range.mp hj)]
  unfold C
  rw [h,sum_const,nsmul_eq_mul,card_range,mul_one]
  rfl

lemma qualifying_ne {L i h : ℕ} {R : ℕ → ℕ} (hi : h≤i) (hR : ∀ j<i, R j≤L) :
     (qualifying L R i h).Nonempty := by
  exact ⟨L,mem_filter.mpr ⟨mem_range.mpr (by omega),(C_short_cap hR).symm ▸ hi⟩⟩

lemma quantile_zero (L i : ℕ) (R : ℕ → ℕ) : quantile L R i 0=0 := by
  have he : qualifying L R i 0 = range (L+1) := by ext q; simp [qualifying]
  have hn : (qualifying L R i 0).Nonempty := ⟨0,by simp [he]⟩
  unfold quantile
  rw [dif_pos hn]
  have hm := min'_le (qualifying L R i 0) 0 (by simp [he])
  omega

lemma quantile_mem {L i h : ℕ} {R : ℕ → ℕ} (hi : h≤i) (hR : ∀ j<i, R j≤L) :
    quantile L R i h ∈ qualifying L R i h := by
  have hn := qualifying_ne hi hR
  unfold quantile
  rw [dif_pos hn]
  exact min'_mem _ _

lemma quantile_le_iff {L i h x : ℕ} {R : ℕ → ℕ} (hi : h≤i) (hR : ∀ j<i, R j≤L) :
    quantile L R i h≤x ↔ h≤C (shorts R x) i := by
  have hm := quantile_mem hi hR
  have hl : quantile L R i h≤L := by
    have ht := mem_range.mp (mem_filter.mp hm).1
    omega
  constructor
  · intro hx
    exact (mem_filter.mp hm).2.trans (C_short_mono R i hx)
  · intro hx
    by_cases he : x≤L
    · have hxmem : x∈qualifying L R i h := mem_filter.mpr ⟨mem_range.mpr (by omega), hx⟩
      have hn := qualifying_ne hi hR
      unfold quantile
      rw [dif_pos hn]
      exact min'_le _ _ hxmem
    · omega

lemma lt_quantile_iff {L i h x : ℕ} {R : ℕ → ℕ} (hi : h≤i) (hR : ∀ j<i, R j≤L) :
    x<quantile L R i h ↔ C (shorts R x) i<h := by
  rw [←not_le,quantile_le_iff hi hR,not_le]

theorem earlier_quantile_monotone {L i j h h' : ℕ} {R : ℕ → ℕ}
    (hij : i≤j) (hi : h≤i) (hj : h'≤j)
    (hr : h+(j-i)≤h') (hR : ∀ k<j, R k≤L) :
    quantile L R i h≤quantile L R j h' := by
  have hRi : ∀ k<i, R k≤L := fun k hk => hR k (hk.trans_le hij)
  apply (quantile_le_iff hi hRi).mpr
  have hm := quantile_mem hj hR
  have hc : h'≤C (shorts R (quantile L R j h')) j := (mem_filter.mp hm).2
  have hh := C_parts (shorts R (quantile L R j h')) hij
  have ht : (∑ i0 ∈ range (j-i), if shorts R (quantile L R j h') (i+i0) then (1:ℕ) else 0) ≤ j-i := by
    have hu : (∑ i0 ∈ range (j-i), if shorts R (quantile L R j h') (i+i0) then (1:ℕ) else 0) ≤
         ∑ _ ∈ range (j-i), (1:ℕ) := by
      apply sum_le_sum
      intro k hk
      split_ifs <;> omega
    simpa using hu
  omega

theorem observed_over_full {L i j h : ℕ} {R : ℕ → ℕ}
    (hij : i≤j) (hi : h≤i) (hR : ∀ k<j, R k≤L) :
    quantile L R j h≤quantile L R i h := by
  have hRi : ∀ k<i, R k≤L := fun k hk => hR k (hk.trans_le hij)
  apply (quantile_le_iff (hi.trans hij) hR).mpr
  exact (mem_filter.mp (quantile_mem hi hRi)).2.trans (C_mono _ hij)

#print axioms quantile_le_iff
#print axioms earlier_quantile_monotone
#print axioms observed_over_full
end RankTransfer.NoisyOrdinal
