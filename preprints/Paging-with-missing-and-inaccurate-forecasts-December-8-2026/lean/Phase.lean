import HolePotential

open Finset
open scoped BigOperators
noncomputable section
namespace AutoMath.PassivePaging

def av (S : Finset ℕ) (f : ℕ → ℝ) : ℝ := (∑ q ∈ S, f q)/(S.card:ℝ)

lemma av_mono (S : Finset ℕ) (f g : ℕ → ℝ) (h : ∀ q∈S,f q≤g q) :
    av S f ≤ av S g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

lemma av_add (S : Finset ℕ) (f g : ℕ → ℝ) :
    av S (fun q => f q+g q) = av S f+av S g := by
  simp [av,sum_add_distrib,add_div]

lemma av_mul (S : Finset ℕ) (f : ℕ → ℝ) (a : ℝ) :
    av S (fun q => a*f q)=a*av S f := by
  unfold av
  rw [←mul_sum,mul_div_assoc]

lemma av_const (S : Finset ℕ) (h : 0<S.card) (a : ℝ) : av S (fun _=>a)=a := by
  have hp : (S.card:ℝ)≠0 := by exact_mod_cast h.ne'
  unfold av
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_div_cancel_right₀ _ hp

structure Fallback where
  select : Finset ℕ → ℕ
  member : ∀ S : Finset ℕ, S.Nonempty → select S∈S

def greedy (F : Fallback) (r : ℕ) (H A : Finset ℕ) : ℕ :=
  let S := candidates r H
  if h : (S∩A).Nonempty then (S∩A).min' h
  else F.select S

lemma greedy_mem (F : Fallback) (r : ℕ) (H A : Finset ℕ) (hne : (candidates r H).Nonempty) :
    greedy F r H A ∈ candidates r H := by
  dsimp [greedy]
  split_ifs with hh
  · exact (mem_inter.mp (min'_mem _ hh)).1
  · exact F.member _ hne

lemma greedy_protected (F : Fallback) {r b c : ℕ} {H A : Finset ℕ} (hc : H.card<c)
    (hpre : r≤b ∨ c≤(A.filter (fun q=>q<b)).card) (hne : (candidates r H).Nonempty) :
    greedy F r H A < b := by
  rcases hpre with hp|hp
  · exact (mem_range.mp (mem_sdiff.mp (greedy_mem F r H A hne)).1).trans_le hp
  by_cases hbr : r≤b
  · exact (mem_range.mp (mem_sdiff.mp (greedy_mem F r H A hne)).1).trans_le hbr
  have hx : ∃ q, q∈A.filter (fun q=>q<b) ∧ q∉H := by
    by_contra! hf
    have he := card_le_card (show A.filter (fun q=>q<b) ⊆ H from fun q hq => hf q hq)
    omega
  obtain ⟨q,hq,hqh⟩ := hx
  obtain ⟨hqa,hqb⟩ := mem_filter.mp hq
  have hq' : q∈candidates r H∩A := mem_inter.mpr ⟨
    mem_sdiff.mpr ⟨mem_range.mpr (by omega),hqh⟩,hqa⟩
  have hh : (candidates r H∩A).Nonempty := ⟨q,hq'⟩
  unfold greedy
  rw [dif_pos hh]
  exact (min'_le _ _ hq').trans_lt hqb

inductive Step where
  | clean
  | old
  deriving DecidableEq

def nClean : List Step → ℕ
  | [] => 0
  | .clean::xs => 1+nClean xs
  | .old::xs => nClean xs

def nOld : List Step → ℕ
  | [] => 0
  | .clean::xs => nOld xs
  | .old::xs => 1+nOld xs

-- The exact finite expectation on the trace of first occurrences in one phase.
-- Old labels count down; the last c labels represent dead pages.
def phaseCost (F : Fallback) (A : Finset ℕ) : List Step → ℕ → Finset ℕ → ℝ
  | [],_,_ => 0
  | .clean::xs,r,H => 1+phaseCost F A xs r (insert (greedy F r H A) H)
  | .old::xs,r,H =>
    if r-1∈H then
      let H' := H.erase (r-1)
      1+av (candidates (r-1) H') (fun q=>phaseCost F A xs (r-1) (insert q H'))
    else phaseCost F A xs (r-1) H

lemma insert_potential (c : ℕ) (q : ℕ) (H : Finset ℕ) (h : q∉H) :
    potential c (insert q H)=potential c H+weight c q := by
  simp [potential,sum_insert h,add_comm]

lemma erase_potential (c : ℕ) (q : ℕ) (H : Finset ℕ) (h : q∈H) :
    potential c (H.erase q)=potential c H-weight c q := by
  have hh := sum_erase_add H (weight c) h
  unfold potential
  linarith

lemma pot_nonneg (c : ℕ) (H : Finset ℕ) : 0≤potential c H :=
  sum_nonneg (fun q _ => wt_nonneg c q)

lemma low_budget {c r : ℕ} (hr : 0<r) (hl : r-1<4*c) :
    min r (4*c)=min (r-1) (4*c)+1 := by omega

lemma old_restrict {r : ℕ} {H : Finset ℕ} (h : H⊆range r) :
    H.erase (r-1)⊆range (r-1) := by
  intro q hq
  have hh := mem_erase.mp hq
  have hp := mem_range.mp (h hh.2)
  exact mem_range.mpr (by omega)

theorem phase_amortized (c b : ℕ) (hc : 0<c) (F : Fallback) (A : Finset ℕ) (xs : List Step)
    (r : ℕ) (H : Finset ℕ)
    (hcount : H.card+nClean xs≤c) (hold : nOld xs+c≤r)
    (hH : H⊆range r) (hs : H⊆range b)
    (hpre : r≤b ∨ c≤(A.filter (fun q=>q<b)).card) :
    phaseCost F A xs r H ≤
      (nClean xs:ℝ)*(1+4*weight c b)+4*potential c H+(min r (4*c):ℕ) := by
  induction xs generalizing r H with
  | nil =>
    simp [phaseCost,nClean]
    have hh := pot_nonneg c H
    positivity
  | cons a xs ih =>
    cases a with
    | clean =>
      simp only [phaseCost,nClean] at *
      simp only [nOld] at hold
      have hh : H.card<c := by omega
      have hp : c-1<r := by omega
      have hne : (candidates r H).Nonempty := card_pos.mp (candidates_pos (c := c-1) (by omega) hp)
      let q := greedy F r H A
      have hq := greedy_mem F r H A hne
      have hqb := greedy_protected F hh hpre hne
      have hqi := (mem_sdiff.mp hq).1
      have hqn := (mem_sdiff.mp hq).2
      have hnew : (insert q H).card+nClean xs≤c := by rw [card_insert_of_not_mem hqn]; omega
      have hnewH : insert q H⊆range r := insert_subset hqi hH
      have hnewS : insert q H⊆range b := insert_subset (mem_range.mpr hqb) hs
      have h := ih r (insert q H) hnew hold hnewH hnewS hpre
      rw [insert_potential c q H hqn] at h
      have hw : weight c q≤weight c b := wt_mono c (Nat.le_of_lt hqb)
      simp only [Nat.cast_add,Nat.cast_one]
      change 1+phaseCost F A xs r (insert q H) ≤ _
      linarith
    | old =>
      have hr : 0<r := by simp [nOld] at hold; omega
      have hhold : nOld xs+c≤r-1 := by simp [nOld] at hold; omega
      simp only [phaseCost,nClean] at *
      by_cases hhit : r-1∈H
      · rw [if_pos hhit]
        let H' := H.erase (r-1)
        let S := candidates (r-1) H'
        have hHr : H'⊆range (r-1) := old_restrict hH
        have hHs : H'⊆range b := (erase_subset _ _).trans hs
        have hcard : H'.card+1=H.card := card_erase_add_one hhit
        have hcn : H'.card<c := by omega
        have hpos : 0<S.card := candidates_pos (c := c-1) (by omega) (by omega)
        have hpre' : r-1≤b := (mem_range.mp (hs hhit)).le
        let P := (nClean xs:ℝ)*(1+4*weight c b)+ (min (r-1) (4*c):ℕ)+4*potential c H'
        have hsum : av S (fun q => phaseCost F A xs (r-1) (insert q H')) ≤
                       P+4*av S (weight c) := by
          calc
            _ ≤ av S (fun q=>P+4*weight c q) := by
              apply av_mono
              intro q hq
              have hf := mem_sdiff.mp hq
              have hn : (insert q H').card+nClean xs≤c := by
                rw [card_insert_of_not_mem hf.2,hcard]
                exact hcount
              have hg : insert q H'⊆range (r-1) := insert_subset hf.1 hHr
              have hb : insert q H'⊆range b := insert_subset
                (mem_range.mpr ((mem_range.mp hf.1).trans_le hpre')) hHs
              have ht := ih (r-1) (insert q H') hn hhold hg hb (Or.inl hpre')
              rw [insert_potential c q H' hf.2] at ht
              dsimp [P]
              linarith
            _ = _ := by
              rw [av_add,av_const _ hpos,av_mul]
        have hpot : potential c H'=potential c H-weight c (r-1) := erase_potential _ _ _ hhit
        have hmn : (min (r-1) (4*c):ℕ)≤min r (4*c) := min_le_min_right _ (by omega)
        have hmn' : ((min (r-1) (4*c):ℕ):ℝ)≤(min r (4*c):ℕ) := by exact_mod_cast hmn
        change 1+av S (fun q => phaseCost F A xs (r-1) (insert q H')) ≤ _
        by_cases hlarge : 4*c≤r-1
        · have hav : av S (weight c)+1/4≤weight c (r-1) := stale_candidate_avg hc hlarge hcn.le
          dsimp [P] at hsum
          linarith
        · have hav : av S (weight c)≤weight c (r-1) := plain_candidate_avg hpos
          have hlow := low_budget hr (by omega : r-1<4*c)
          have hcast : ((min r (4*c):ℕ):ℝ)=(min (r-1) (4*c):ℕ)+1 := by exact_mod_cast hlow
          dsimp [P] at hsum
          linarith
      · rw [if_neg hhit]
        have hh := old_restrict hH
        rw [erase_eq_of_not_mem hhit] at hh
        have hpre' : r-1≤b ∨ c≤(A.filter (fun q=>q<b)).card :=
          hpre.imp_left (fun h=> by omega)
        have ht := ih (r-1) H hcount hhold hh hs hpre'
        have hmn : ((min (r-1) (4*c):ℕ):ℝ)≤(min r (4*c):ℕ) := by
          exact_mod_cast min_le_min_right (4*c) (show r-1≤r by omega)
        linarith

theorem phase_bound (c k b : ℕ) (hc : 0<c) (F : Fallback) (A : Finset ℕ) (xs : List Step)
    (hC : nClean xs=c) (hO : nOld xs+c≤k)
    (hB : k≤b ∨ c≤(A.filter (fun q=>q<b)).card) :
    phaseCost F A xs k ∅ ≤ (c:ℝ)*(5+4*weight c b) := by
  have h := phase_amortized c b hc F A xs k ∅ (by simp [hC]) hO (empty_subset _) (empty_subset _) hB
  have hh : ((min k (4*c):ℕ):ℝ)≤4*(c:ℝ) := by exact_mod_cast min_le_right k (4*c)
  simp only [hC,potential,sum_empty,mul_zero,zero_add,add_zero] at h
  linarith

#print axioms phase_bound
end AutoMath.PassivePaging

