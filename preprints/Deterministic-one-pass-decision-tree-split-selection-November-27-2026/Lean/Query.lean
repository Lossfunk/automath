import Streaming
import SplitGuarantee
import Mathlib.Data.Rat.Cast.Order
namespace MergeableSplit
open Finset
open scoped BigOperators
variable {h : ℕ}

def sparseEst (c : Sparse h) (j : ℕ) : ℕ := c.sum (fun v w=>if hi v≤j then w else 0)

theorem sparseEst_eq (c : Sparse h) (j : ℕ) : sparseEst c j=estimate c j := by
  apply Finsupp.sum_fintype
  intro i; split <;> rfl

theorem estimate_le_total (c : Sparse h) (j : ℕ) : sparseEst c j≤sparseTotal c := by
  rw [sparseEst_eq,sparseTotal_eq,estimate]
  apply Finset.sum_le_sum
  intro v _
  split <;> simp

theorem estimate_holds {R : Type*} [Fintype R] {K : ℕ}
    {x : R→Fin (2^h)} {w : R→ℕ} {c : Sparse h} (H : holds K x w c) (j : ℕ) :
    sparseEst c j≤truePrefix x w j ∧ K*(truePrefix x w j-sparseEst c j)≤h*total w := by
  obtain ⟨⟨a,ha,he⟩,hc⟩ := H
  rw [he] at hc
  have hp (v : Node h) (hh : depth v<h) :=
    (total_counter w a) ▸ hc v hh
  rw [sparseEst_eq,he]
  exact rank_bounds x w a ha K j hp

def cuts (c d : Sparse h) (N : ℕ) : Finset ℕ :=
  insert 0 (insert N (((c.support ∪ d.support).image hi).filter (fun j=>j≤N)))

theorem cuts_in_range (c d : Sparse h) (N : ℕ) : ∀ j∈cuts c d N, j≤N := by
  intro j hj
  simp only [cuts,mem_insert,mem_filter] at hj
  rcases hj with rfl|rfl|⟨_,h⟩
  · omega
  · omega
  · exact h

theorem cuts_card (c d : Sparse h) (N : ℕ) : (cuts c d N).card≤c.support.card+d.support.card+2 := by
  unfold cuts
  have hcard : (((c.support ∪ d.support).image hi).filter (fun j=>j≤N)).card
      ≤c.support.card+d.support.card :=
    (card_filter_le _ _).trans (card_image_le.trans (card_union_le c.support d.support))
  have e₁ := card_insert_le 0 (insert N (((c.support ∪ d.support).image hi).filter (fun j=>j≤N)))
  have e₂ := card_insert_le N (((c.support ∪ d.support).image hi).filter (fun j=>j≤N))
  omega

theorem same_score_cut (c d : Sparse h) {N j : ℕ} (hj : j≤N) :
    ∃ k∈cuts c d N, sparseEst c k=sparseEst c j ∧ sparseEst d k=sparseEst d j := by
  let Q := (cuts c d N).filter (fun k=>k≤j)
  have hn : Q.Nonempty := ⟨0,mem_filter.mpr ⟨by simp [cuts],Nat.zero_le j⟩⟩
  let k := Q.max' hn
  have hk := mem_filter.mp (max'_mem Q hn)
  refine ⟨k,hk.1,?_⟩
  have he (c' : Sparse h) (hc : c'.support⊆c.support∪d.support) :
      sparseEst c' k=sparseEst c' j := by
    unfold sparseEst Finsupp.sum
    apply Finset.sum_congr rfl
    intro v hv
    have hh : hi v≤k ↔ hi v≤j := by
      constructor
      · intro h
        exact h.trans hk.2
      · intro h
        have hcut : hi v∈cuts c d N := by
          unfold cuts
          exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr
            ⟨mem_image_of_mem _ (hc hv),h.trans hj⟩))
        exact le_max' _ _ (mem_filter.mpr ⟨hcut,h⟩)
    simp [hh]
  exact ⟨he c subset_union_left,he d subset_union_right⟩

def rationalScore (M n s : ℕ) : ℚ :=
  let a : ℚ := if n=0 then M else min (M:ℚ) ((s:ℚ)/n)
  2*a*s-a^2*n

theorem ratScore_cast (M n s : ℕ) : (rationalScore M n s : ℝ)=score M n s := by
  unfold rationalScore score affineScore prediction
  have he :
      ((if n=0 then (M:ℚ) else min (M:ℚ) ((s:ℚ)/n) : ℚ):ℝ) =
        if (n:ℝ)=0 then (M:ℝ) else min (M:ℝ) ((s:ℝ)/n) := by
    by_cases hz : n=0
    · subst n; simp
    · have hz' : (n:ℝ)≠0 := by exact_mod_cast hz
      simp only [hz,hz',if_false]
      by_cases hh : (M:ℚ)≤(s:ℚ)/n
      · have hh' : ((M:ℚ):ℝ)≤(((s:ℚ)/n:ℚ):ℝ) := Rat.cast_le.mpr hh
        simp only [Rat.cast_natCast,Rat.cast_div] at hh'
        rw [min_eq_left hh,min_eq_left hh',Rat.cast_natCast]
      · have hle := le_of_not_ge hh
        have hh' : (((s:ℚ)/n:ℚ):ℝ)≤((M:ℚ):ℝ) := Rat.cast_le.mpr hle
        simp only [Rat.cast_natCast,Rat.cast_div] at hh'
        rw [min_eq_right hle,min_eq_right hh',Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  push_cast
  rw [he]

def rationalTwo (M m total n s : ℕ) : ℚ :=
  rationalScore M n s + rationalScore M (m-n) (total-s)

theorem ratTwo_cast {M m total n s : ℕ} (hn : n≤m) (hs : s≤total) :
    (rationalTwo M m total n s : ℝ) = twoScore M m total n s := by
  unfold rationalTwo twoScore
  rw [Rat.cast_add,ratScore_cast,ratScore_cast,Nat.cast_sub hn,Nat.cast_sub hs]

def queryScore (c d : Sparse h) (M j : ℕ) : ℚ :=
  rationalTwo M (sparseTotal c) (sparseTotal d) (sparseEst c j) (sparseEst d j)

theorem cuts_nonempty (c d : Sparse h) (N : ℕ) : (cuts c d N).Nonempty := ⟨0,by simp [cuts]⟩

def maximizeImage (c d : Sparse h) (M N : ℕ) : ℚ :=
  ((cuts c d N).image (queryScore c d M)).max'
    ((cuts_nonempty c d N).image _)

def optimalCuts (c d : Sparse h) (M N : ℕ) : Finset ℕ :=
  (cuts c d N).filter (fun j=>queryScore c d M j=maximizeImage c d M N)

theorem optimalCuts_nonempty (c d : Sparse h) (M N : ℕ) : (optimalCuts c d M N).Nonempty := by
  have hm := max'_mem ((cuts c d N).image (queryScore c d M))
    ((cuts_nonempty c d N).image (queryScore c d M))
  obtain ⟨j,hj,he⟩ := mem_image.mp hm
  exact ⟨j,mem_filter.mpr ⟨hj,he⟩⟩

/-- Smallest maximizing event. The image maximum and tie breaker can be
computed together by a sweep that visits the sorted event keys. -/
def bestCut (c d : Sparse h) (M N : ℕ) : ℕ :=
  (optimalCuts c d M N).min' (optimalCuts_nonempty c d M N)

theorem bestCut_valid (c d : Sparse h) (M N : ℕ) : bestCut c d M N≤N :=
  cuts_in_range c d N _ (mem_filter.mp (min'_mem _ (optimalCuts_nonempty c d M N))).1

theorem bestCut_maximizes (c d : Sparse h) (M : ℕ) {N j : ℕ} (hj : j≤N) :
    queryScore c d M j≤queryScore c d M (bestCut c d M N) := by
  obtain ⟨k,hk,hc,hd⟩ := same_score_cut c d hj
  have he : queryScore c d M k=queryScore c d M j := by unfold queryScore; rw [hc,hd]
  have htop : queryScore c d M (bestCut c d M N)=maximizeImage c d M N :=
    (mem_filter.mp (min'_mem _ (optimalCuts_nonempty c d M N))).2
  rw [htop,←he]
  exact le_max' _ _ (mem_image_of_mem _ hk)

#print axioms bestCut_maximizes
end MergeableSplit
