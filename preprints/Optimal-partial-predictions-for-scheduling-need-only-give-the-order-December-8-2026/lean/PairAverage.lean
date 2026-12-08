import Weights

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer
variable {α : Type} [DecidableEq α]

lemma choose_pair_ratio (n B : ℕ) (h : B ≤ n) :
    ((n.choose B:ℝ) / (n+2).choose (B+2)) =
      ((B:ℝ)+2)*((B:ℝ)+1)/(((n:ℝ)+2)*((n:ℝ)+1)) := by
  have h₁ := Nat.succ_mul_choose_eq n B
  have h₂ := Nat.succ_mul_choose_eq (n+1) (B+1)
  have h₁' : ((n:ℝ)+1)*(n.choose B:ℝ) = ((n+1).choose (B+1):ℝ)*((B:ℝ)+1) := by
    exact_mod_cast h₁
  have h₂' : ((n:ℝ)+2)*((n+1).choose (B+1):ℝ) = ((n+2).choose (B+2):ℝ)*((B:ℝ)+2) := by
    exact_mod_cast h₂
  apply (div_eq_div_iff (by exact_mod_cast (Nat.choose_pos (by omega : B+2≤n+2)).ne')
      (by positivity)).2
  calc
    _ = ((n:ℝ)+2)*(((n:ℝ)+1)*(n.choose B:ℝ)) := by ring
    _ = _ := by
      rw [h₁',show ((n:ℝ)+2)*(((n+1).choose (B+1):ℝ)*((B:ℝ)+1)) =
        (((n:ℝ)+2)*((n+1).choose (B+1):ℝ))*((B:ℝ)+1) by ring,h₂']
      ring

theorem ordered_sample_average {s : Finset α} {m : ℕ} (p : α → α → ℝ) (h : m ≤ s.card)
    (hn : 1 < s.card) :
    (∑ I ∈ s.powersetCard m, orderedTotal I p) / (s.card.choose m:ℝ) =
      ((m:ℝ)*((m:ℝ)-1)/((s.card:ℝ)*((s.card:ℝ)-1)))*orderedTotal s p := by
  rcases m with _|m
  · simp [orderedTotal]
  rcases m with _|m
  · have he : (∑ I ∈ s.powersetCard 1, orderedTotal I p) = 0 := by
      apply sum_eq_zero
      intro I hi
      obtain ⟨a,rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hi).2
      simp [orderedTotal]
    rw [he]
    norm_num
  rw [sum_orderedTotal]
  have ht : (s.card-2)+2=s.card := by omega
  have hh : m ≤ s.card-2 := by omega
  have hr := choose_pair_ratio (s.card-2) m hh
  rw [ht] at hr
  push_cast at *
  have hn' : ((s.card:ℝ)-2) + 2 = (s.card:ℝ) := by ring
  have hn'' : ((s.card:ℝ)-2) + 1 = (s.card:ℝ)-1 := by ring
  rw [Nat.cast_sub (by omega : 2≤s.card)] at hr
  norm_num only [Nat.cast_ofNat] at hr
  rw [hn',hn''] at hr
  have he : (↑((s.card-2).choose m):ℝ) * orderedTotal s p /
      ↑(s.card.choose (m+1+1)) = ((s.card-2).choose m:ℝ) /
        ↑(s.card.choose (m+1+1)) * orderedTotal s p := by ring
  rw [he,hr]
  ring

lemma complement_image (s : Finset α) {B : ℕ} (hB : B ≤ s.card) :
    (s.powersetCard B).image (fun I => s \ I) = s.powersetCard (s.card-B) := by
  ext T
  simp only [mem_image,mem_powersetCard]
  constructor
  · rintro ⟨I,⟨hi,hc⟩,rfl⟩
    exact ⟨sdiff_subset,by rw [card_sdiff hi,hc]⟩
  · rintro ⟨ht,hc⟩
    refine ⟨s\T,⟨sdiff_subset,?_⟩,Finset.sdiff_sdiff_eq_self ht⟩
    rw [card_sdiff ht,hc]
    omega

lemma complement_inj (s : Finset α) (B : ℕ) :
    (↑(s.powersetCard B) : Set (Finset α)).InjOn (fun I => s\I) := by
  intro I hi J hj e
  have hI := (mem_powersetCard.mp hi).1
  have hJ := (mem_powersetCard.mp hj).1
  have hh : s\(s\I)=s\(s\J) := congrArg (fun T => s\T) e
  rwa [Finset.sdiff_sdiff_eq_self hI,Finset.sdiff_sdiff_eq_self hJ] at hh

theorem complement_pair_average {s : Finset α} {m : ℕ} (p : α → α → ℝ) (h : m ≤ s.card)
    (hn : 1 < s.card) :
    (∑ I ∈ s.powersetCard m, orderedTotal (s\I) p) / (s.card.choose m:ℝ) =
      ((((s.card-m:ℕ):ℝ)*(((s.card-m:ℕ):ℝ)-1))/((s.card:ℝ)*((s.card:ℝ)-1)))*
      orderedTotal s p := by
  have hi := sum_image (f := fun T => orderedTotal T p) (complement_inj s m)
  rw [complement_image s h] at hi
  rw [← hi]
  have hh := ordered_sample_average (s := s) (m := s.card-m) p (by omega) hn
  rw [Nat.choose_symm h] at hh
  exact hh

#print axioms ordered_sample_average
#print axioms complement_pair_average
end RankTransfer
