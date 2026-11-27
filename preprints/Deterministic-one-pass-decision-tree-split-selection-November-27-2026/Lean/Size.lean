import Rank
namespace MergeableSplit
open Finset
open scoped BigOperators

variable {h : ℕ}
def sizeSupport (c : Node h→ℕ) : Finset (Node h) := univ.filter (fun v=>0<c v)
def nonrootSupport (c : Node h→ℕ) : Finset (Node h) := (sizeSupport c).erase (root h)
def directChildMass (c : Node h→ℕ) (u : Node h) : ℕ :=
  ∑ v, if v≠root h ∧ parent v=u then c v else 0
def activeParents (c : Node h→ℕ) : Finset (Node h) :=
  univ.filter (fun u => 0<directChildMass c u)
def Normal (K : ℕ) (c : Node h→ℕ) : Prop :=
  ∀ u∈activeParents c, (∑ v,c v) < K*(c u+directChildMass c u)

theorem direct_sum_le (c : Node h→ℕ) : (∑ u, directChildMass c u)≤∑ v,c v := by
  classical
  unfold directChildMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro v _
  by_cases hv : v=root h
  · simp [hv]
  · rw [Finset.sum_eq_single (parent v)]
    · simp [hv]
    · intro u _ hu
      simp [Ne.symm hu]
    · simp

theorem active_size {K : ℕ} (c : Node h→ℕ) (hn : Normal K c) :
    (activeParents c).card≤2*K := by
  let W := ∑ v,c v
  have hcv (v : Node h) : c v≤W :=
    Finset.single_le_sum (fun x _=>Nat.zero_le (c x)) (mem_univ v)
  by_cases hw : W=0
  · have hz (v : Node h) : c v=0 := by have := hcv v; omega
    have hh : activeParents c=∅ := by
      ext u
      simp [activeParents,directChildMass,hz]
    simp [hh]
  have h0 : 0<W := Nat.pos_of_ne_zero hw
  have hsum : (activeParents c).card*W≤K*(2*W) := by
    calc
      _ = ∑ u∈activeParents c,W := by simp
      _ ≤ ∑ u∈activeParents c,K*(c u+directChildMass c u) :=
        Finset.sum_le_sum (fun u hu=>(hn u hu).le)
      _ ≤ ∑ u,K*(c u+directChildMass c u) :=
        Finset.sum_le_sum_of_subset (subset_univ _)
      _ = K*((∑ u,c u)+∑ u,directChildMass c u) := by rw [← Finset.mul_sum,Finset.sum_add_distrib]
      _ ≤ K*(2*W) := Nat.mul_le_mul_left K (by
        have := direct_sum_le c
        change W+∑ u,directChildMass c u≤2*W
        omega)
  rw [← Nat.mul_assoc,Nat.mul_comm K 2] at hsum
  exact Nat.le_of_mul_le_mul_right hsum h0

def side (v : Node h) : Fin 2 := ⟨pos v%2,by omega⟩
theorem parent_side_inj {v w : Node h} (hv : v≠root h) (hw : w≠root h)
    (hp : parent v=parent w) (hs : side v=side w) : v=w := by
  have hdv : 0<depth v := by
    by_contra hn
    exact hv (root_unique (by omega))
  have hdw : 0<depth w := by
    by_contra hn
    exact hw (root_unique (by omega))
  have hd := congrArg depth hp
  have hpos := congrArg pos hp
  have hside := congrArg Fin.val hs
  simp only [parent_depth] at hd
  simp only [parent_pos] at hpos
  change pos v%2=pos w%2 at hside
  exact ext_node (by omega) (by omega)

theorem support_size {K : ℕ} (c : Node h→ℕ) (hn : Normal K c) :
    (sizeSupport c).card ≤ 4*K+1 := by
  classical
  have hA : (nonrootSupport c).card≤((activeParents c) ×ˢ (univ : Finset (Fin 2))).card := by
    apply Finset.card_le_card_of_injOn (fun v=>(parent v,side v))
    · intro v hv
      obtain ⟨hnr,hps⟩ := mem_erase.mp hv
      have hp : 0<c v := (mem_filter.mp hps).2
      apply mem_product.mpr
      refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_univ _⟩
      have he : c v≤directChildMass c (parent v) := by
        have H := Finset.single_le_sum (f := fun w =>
          if w≠root h ∧ parent w=parent v then c w else 0)
          (fun w _=>Nat.zero_le _) (mem_univ v)
        simpa [hnr,directChildMass] using H
      exact hp.trans_le he
    · intro u hu v hv he
      exact parent_side_inj (mem_erase.mp hu).1 (mem_erase.mp hv).1
        (congrArg Prod.fst he) (congrArg Prod.snd he)
  rw [Finset.card_product] at hA
  simp only [Finset.card_univ,Fintype.card_fin] at hA
  have he := active_size c hn
  have hs : (sizeSupport c).card ≤ (nonrootSupport c).card+1 := by
    by_cases hmem : root h∈sizeSupport c
    · unfold nonrootSupport
      rw [card_erase_of_mem hmem]
      have hp := card_pos.mpr ⟨_,hmem⟩
      omega
    · simp [nonrootSupport,erase_eq_of_not_mem hmem]
  omega

#print axioms support_size
end MergeableSplit
