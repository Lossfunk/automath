import Floor

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer

lemma min_raise {b x v : ℝ} (hx : 1 ≤ x) (hb : 0 ≤ b) :
    min (x*v) b ≤ x*min v b := by
  rw [← min_scale x (by linarith : 0 ≤ x)]
  exact min_le_min le_rfl (by nlinarith [mul_nonneg (sub_nonneg.mpr hx) hb])

lemma max_min_le_add {u v b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ b) :
    min (max u v) b ≤ min u b + min v b := by
  rcases le_total u v with h|h
  · rw [max_eq_right h]
    linarith [le_min hu hb]
  · rw [max_eq_left h]
    linarith [le_min hv hb]

theorem raised_mixed {a b z x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hx : 1 ≤ x) (hx' : x ≤ 51/50) :
    mixed a b (x*max z (a/400)) ≤ (51/50)*(mixed a b z+min (a/400) b) := by
  have hf : 0 ≤ a/400 := by positivity
  have hm : 0 ≤ max z (a/400) := hz.trans (le_max_left _ _)
  have hzz : z ≤ x*max z (a/400) := by
    exact (le_max_left _ _).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hx) hm])
  have hmin := min_raise (v := max z (a/400)) hx hb
  have hmv := mul_le_mul_of_nonneg_left (max_min_le_add hz hf hb) (show 0 ≤ x by linarith)
  have hmv' := mul_le_mul_of_nonneg_right hx' (add_nonneg (le_min hz hb) (le_min hf hb))
  unfold mixed
  split_ifs with h1 h2 h3
  · linarith
  · exact False.elim (h2 (hzz.trans_lt h1))
  · linarith
  · linarith

def deletionIndex (j r : ℕ) := if j ≤ r then r+1 else r

lemma deletion_index_inj (j : ℕ) : StrictMono (deletionIndex j) := by
  intro r s h
  unfold deletionIndex
  split_ifs <;> omega

lemma deletion_index_range {B i j : ℕ} (hi : i < B) :
    deletionIndex (j+1) (i+1)-1 < B+1 := by
  unfold deletionIndex
  split_ifs <;> omega

lemma deletion_index_inj_on {B j : ℕ} :
    (↑(range B) : Set ℕ).InjOn (fun i => deletionIndex (j+1) (i+1)-1) := by
  intro i _ k _ h
  change deletionIndex (j+1) (i+1)-1 = deletionIndex (j+1) (k+1)-1 at h
  have hp (r : ℕ) : 1 ≤ deletionIndex (j+1) (r+1) := by
    unfold deletionIndex; split_ifs <;> omega
  have hh : deletionIndex (j+1) (i+1) = deletionIndex (j+1) (k+1) := by
    have := hp i
    have := hp k
    omega
  have := (deletion_index_inj (j+1)).injective hh
  omega

lemma floor_row_le {B j : ℕ} (b : ℕ → ℝ)
    (hp : ∀ i, 1 ≤ i → i ≤ B+1 → 0 ≤ b i) (hj : j < B+1) :
    (∑ i ∈ range B, min ((deleted b (j+1) (i+1))/400) (b (j+1))) ≤
      ∑ i ∈ range (B+1), min (b (i+1)/400) (b (j+1)) := by
  let f := fun i => deletionIndex (j+1) (i+1)-1
  have hsub : (range B).image f ⊆ range (B+1) := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (deletion_index_range (mem_range.mp hk))
  calc
    _ = ∑ i ∈ (range B).image f, min (b (i+1)/400) (b (j+1)) := by
      rw [sum_image deletion_index_inj_on]
      apply sum_congr rfl
      intro i _
      have hix : f i + 1 = deletionIndex (j+1) (i+1) := by
        dsimp [f]
        unfold deletionIndex
        split_ifs <;> omega
      rw [hix]
      unfold deleted deletionIndex
      split_ifs <;> rfl
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro i hi _
      have h := mem_range.mp hi
      exact le_min (by linarith [hp (i+1) (by omega) (by omega)])
        (hp (j+1) (by omega) (by omega))

#print axioms raised_mixed
#print axioms floor_row_le
end RankTransfer
