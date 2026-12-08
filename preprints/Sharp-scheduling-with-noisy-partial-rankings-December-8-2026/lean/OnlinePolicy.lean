import OnlineRealization
import NoisyLocal

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.NoisyOrdinal
open RankTransfer RankTransfer.Ordinal RankTransfer.Optimal

-- Interface to the unique value order statistic of the observed prefix.
-- Existence and occurrence in that prefix are proved by realization.
def valueStat (a : ℕ → ℝ) (i h : ℕ) : ℝ := by
  classical
  exact if H : ∃ z, IsObservedOrderStat a i h z then H.choose else 0
def realOrdinary (B : ℕ) (a : ℕ → ℝ) (b : ℝ) (i : ℕ) : ℝ :=
  mixed (a i) b (valueStat a i (slot B i))
def realFinal (B : ℕ) (a : ℕ → ℝ) (b : ℝ) : ℝ :=
  noisyRR (a (B-1)) b (valueStat a (B-2) (slot B (B-2)))
def realMixed (B : ℕ) (a : ℕ → ℝ) (b : ℝ) : ℝ :=
  (3*((∑ i ∈ range (B-1), realOrdinary B a b i)+realFinal B a b)+
   13*(∑ i ∈ range B, realOrdinary B a b i))/16

lemma valueStat_zero (a : ℕ → ℝ) (i : ℕ) : valueStat a i 0=0 := by
  have he : ¬∃ z, IsObservedOrderStat a i 0 z := by
    rintro ⟨z,hz⟩
    exact (show ¬ strictCount a z i < 0 by omega) hz.fewer
  simp [valueStat,he]

lemma valueStat_congr {a a' : ℕ → ℝ} {i h : ℕ} (H : ∀ k < i,a k=a' k) :
    valueStat a i h = valueStat a' i h := by
  have h1 (z : ℝ) : weakCount a z i = weakCount a' z i := by
    unfold weakCount
    apply sum_congr rfl
    intro j hj
    rw [H j (mem_range.mp hj)]
  have h2 (z : ℝ) : strictCount a z i = strictCount a' z i := by
    unfold strictCount
    apply sum_congr rfl
    intro j hj
    rw [H j (mem_range.mp hj)]
  have he (z : ℝ) : IsObservedOrderStat a i h z ↔ IsObservedOrderStat a' i h z := by
    constructor
    · intro hh
      exact ⟨(h1 z) ▸ hh.enough,(h2 z) ▸ hh.fewer⟩
    · intro hh
      exact ⟨(h1 z).symm ▸ hh.enough,(h2 z).symm ▸ hh.fewer⟩
  unfold valueStat
  by_cases hs : ∃ z, IsObservedOrderStat a i h z
  · have hs' : ∃ z, IsObservedOrderStat a' i h z := ⟨_,(he _).mp hs.choose_spec⟩
    rw [dif_pos hs,dif_pos hs']
    exact observed_unique hs.choose_spec ((he _).mpr hs'.choose_spec)
  · have hs' : ¬∃ z, IsObservedOrderStat a' i h z := by
      rintro ⟨z,hz⟩
      exact hs ⟨z,(he _).mpr hz⟩
    rw [dif_neg hs,dif_neg hs']

theorem real_stat_rank_eq (n : ℕ) (R : ℕ → ℕ) (v : ℕ → ℝ) (h0 : v 0=0)
    (hv : Monotone v) {i h : ℕ} (hi : h ≤ i) (hR : ∀ k < i, R k ≤ n) :
    valueStat (fun j => v (R j)) i h = v (quantile n R i h) := by
  by_cases he : h=0
  · rw [he,valueStat_zero,quantile_zero,h0]
  · have hr := quantile_value_realization (show 0 < h by omega) hi R hR v hv
    have hrv : ∃ z, IsObservedOrderStat (fun j => v (R j)) i h z := ⟨_,hr⟩
    unfold valueStat
    rw [dif_pos hrv]
    exact observed_unique hrv.choose_spec hr

lemma real_ordinary_chart (B : ℕ) (R : ℕ → ℕ) (v : ℕ → ℝ) (a : ℕ → ℝ) (hj : ℕ)
    (h0 : v 0=0) (hv : Monotone v) (hR : ∀ j<B+1,R j≤B+1)
    (ha : ∀ k<B,a k=v (gone R hj k)) {i : ℕ} (hi : i<B) :
    realOrdinary B a (v (R hj)) i=ordinaryNoisy B R v i hj := by
  unfold realOrdinary ordinaryNoisy observed
  rw [ha i hi,valueStat_congr (a' := fun k => v (gone R hj k)) (fun k hk => ha k (hk.trans hi))]
  rw [real_stat_rank_eq (B+1) _ v h0 hv (slot_geometry hi).1
    (fun k hk => gone_cap hR hj k (by omega))]

lemma real_final_chart (B : ℕ) (hB : 3≤B) (R : ℕ → ℕ) (v : ℕ → ℝ) (a : ℕ → ℝ) (hj : ℕ)
    (h0 : v 0=0) (hv : Monotone v) (hR : ∀ j<B+1,R j≤B+1)
    (ha : ∀ k<B,a k=v (gone R hj k)) :
    realFinal B a (v (R hj))=finalNoisy B R v hj := by
  unfold realFinal finalNoisy observed
  rw [ha (B-1) (by omega),valueStat_congr (a' := fun k => v (gone R hj k)) (fun k hk => ha k (by omega))]
  have hslot := (slot_geometry (B := B) (i := B-2) (by omega)).1
  rw [real_stat_rank_eq (B+1) _ v h0 hv hslot (fun k hk => gone_cap hR hj k (by omega))]

#print axioms real_stat_rank_eq
#print axioms real_ordinary_chart
end RankTransfer.NoisyOrdinal
