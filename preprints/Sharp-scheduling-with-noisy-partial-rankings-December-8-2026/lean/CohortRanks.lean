import MassTransfer
import RankFibers

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.NoisyOrdinal

def trueLabels (n : ℕ) : Finset ℕ :=
  (range n).map (⟨fun i => i+1,by intro x y h; dsimp at h; omega⟩ : ℕ ↪ ℕ)

lemma mem_trueLabels {n a : ℕ} : a∈trueLabels n ↔ 1≤a ∧ a≤n := by
  unfold trueLabels
  rw [mem_map]
  constructor
  · rintro ⟨i,hi,he⟩
    have hii := mem_range.mp hi
    dsimp at he
    omega
  · rintro ⟨ha,han⟩
    exact ⟨a-1,mem_range.mpr (by omega),by dsimp; omega⟩

lemma card_trueLabels (n : ℕ) : (trueLabels n).card=n := by simp [trueLabels]

theorem full_threshold_count {n : ℕ} (R : ℕ → ℕ)
    (hR : ∀ j<n,1≤R j ∧ R j≤n)
    (hInj : ∀ i<n,∀ j<n,R i=R j → i=j) {q : ℕ} (hq : q≤n) :
    C (shorts R q) n=q := by
  classical
  have hinj : Set.InjOn R (↑(range n) : Set ℕ) :=
    fun i hi j hj he => hInj i (mem_range.mp hi) j (mem_range.mp hj) he
  have he : (range n).image R = trueLabels n := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact mem_trueLabels.mpr (hR j (mem_range.mp hj))
    · rw [card_image_of_injOn hinj,card_range,card_trueLabels]
  have ht : ((range n).filter (fun j => R j≤q)).image R = trueLabels q := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨hjN,hjq⟩ := mem_filter.mp hj
      exact mem_trueLabels.mpr ⟨(hR j (mem_range.mp hjN)).1,hjq⟩
    · intro hx
      obtain ⟨hx1,hxq⟩ := mem_trueLabels.mp hx
      have hmem : x∈(range n).image R := he ▸ mem_trueLabels.mpr ⟨hx1,hxq.trans hq⟩
      obtain ⟨j,hj,he⟩ := mem_image.mp hmem
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,he ▸ hxq⟩,he⟩
  have hinj' : Set.InjOn R (↑((range n).filter (fun j => R j≤q)) : Set ℕ) :=
    fun i hi j hj he => hinj (mem_filter.mp hi).1 (mem_filter.mp hj).1 he
  unfold C shorts
  simp only [decide_eq_true_eq]
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  change ((range n).filter (fun j => R j≤q)).card=q
  rw [←card_image_of_injOn hinj',ht,card_trueLabels]

lemma nominal_formula (n : ℕ) (R h : ℕ → ℕ) {i j : ℕ}
    (hj : j<n) (hm : h i≤n-1) (hR : ∀ j<n,1≤R j ∧ R j≤n)
    (hInj : ∀ i<n,∀ j<n,R i=R j → i=j) :
    nominal n n R h i j = if h i=0 then 0 else clean (R j) (h i-1) := by
  unfold nominal
  by_cases h0 : h i=0
  · simp [h0,quantile_zero]
  · rw [if_neg h0]
    let z := clean (R j) (h i-1)
    have hz : z≤n := by
      dsimp [z,clean]
      split_ifs <;> omega
    have hd : ∀ k<n-1, gone R j k≤n := gone_cap (fun j hj => (hR j hj).2) j
    have hc (q : ℕ) (hq : q≤n) :
        C (shorts (gone R j) q) (n-1) = q-(if R j≤q then 1 else 0) := by
      rw [gone_shorts]
      exact d_total hj (full_threshold_count R hR hInj hq)
    have hz1 : 0<z := by
      dsimp [z,clean]
      split_ifs <;> omega
    apply le_antisymm
    · apply (quantile_le_iff hm hd).mpr
      rw [hc z hz]
      dsimp [z,clean]
      split_ifs <;> omega
    · have hlo : z-1 < quantile n (gone R j) (n-1) (h i) := by
        apply (lt_quantile_iff hm hd).mpr
        rw [hc (z-1) (by omega)]
        dsimp [z,clean]
        split_ifs <;> omega
      omega

#print axioms full_threshold_count
#print axioms nominal_formula
end RankTransfer.NoisyOrdinal
