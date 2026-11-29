import Balls

open Finset
open scoped BigOperators
namespace Unshardable
variable {V : Type*} [Fintype V] [DecidableEq V]

def cheap (w : V→ℕ) (l : ℕ) : Finset V := Finset.univ.filter (fun v => w v≤l)

lemma singleton_volume (w : V→ℕ) (q l : ℕ) :
    1+(cheap w l).card*(q-1) ≤ volume q w l := by
  let P := (cheap w l).image (fun v => ({v} : Finset V))
  have hne : (∅ : Finset V)∉P := by simp [P]
  have hs : insert ∅ P ⊆ allowed w l := by
    intro S h
    rcases (Finset.mem_insert.mp h) with rfl|hh
    · simp [allowed]
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hh
      have h := (Finset.mem_filter.mp hv).2
      simp [allowed, h]
  calc
    _ = ∑ S∈insert ∅ P,(q-1)^S.card := by
      rw [Finset.sum_insert hne]
      simp only [Finset.card_empty,pow_zero]
      congr 1
      rw [Finset.sum_image (fun v _ u _ H => Finset.singleton_injective H)]
      simp
    _ ≤ _ := Finset.sum_le_sum_of_subset hs

lemma binomial_layer_volume (w : V→ℕ) (q l b R : ℕ) (hR : b*l≤R) :
    ((cheap w l).card.choose b) * (q-1)^b ≤ volume q w R := by
  let P := (cheap w l).powersetCard b
  have hh : P ⊆ allowed w R := by
    intro S hS
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hS
    have H : ∑ v∈S,w v≤S.card*l := by
      calc
        _ ≤ ∑ _v∈S,l := Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp (hs hv)).2)
        _ = _ := by simp
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),by rw [hc] at H; exact H.trans hR⟩
  calc
    _ = ∑ S∈P,(q-1)^S.card := by
      rw [Finset.sum_congr rfl (g:=fun _ => (q-1)^b) (fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2])]
      simp [P,Finset.card_powersetCard]
    _ ≤ _ := Finset.sum_le_sum_of_subset hh

variable {M A : Type*} [Fintype M] [Fintype A] [DecidableEq M] [DecidableEq A]

lemma degree_sum (D : M→Finset V) :
    ∑ v, degrees D v = ∑ i, (D i).card := by
  classical
  have hL (v : V) : degrees D v=∑ i : M, if v∈D i then 1 else 0 := by
    rw [← Finset.sum_filter]; simp [degrees,incidence]
  have hR (i : M) : (D i).card=∑ v : V, if v∈D i then 1 else 0 := by
    rw [← Finset.sum_filter]; simp
  simp_rw [hL,hR]
  rw [Finset.sum_comm]

lemma cheap_card_bound (D : M→Finset V) (l : ℕ) (hD : ∀ i, (D i).card≤l)
    (hn : Fintype.card M≤Fintype.card V) :
    Fintype.card V+l*(Fintype.card V-Fintype.card M) ≤
      (l+1)*(cheap (degrees D) l).card := by
  classical
  let n := Fintype.card V
  let k := Fintype.card M
  let L := cheap (degrees D) l
  have hsum : ∑ v, degrees D v ≤ k*l := by
    rw [degree_sum]
    calc
      _ ≤ ∑ _i : M, l := Finset.sum_le_sum (fun i _ => hD i)
      _ = _ := by simp [k]
  let H := (Finset.univ : Finset V)\L
  have hh : (l+1)*H.card ≤ ∑ v, degrees D v := by
    calc
      _ = ∑ _v∈H,(l+1) := by simp [Nat.mul_comm]
      _ ≤ ∑ v∈H,degrees D v := Finset.sum_le_sum (fun v hv => by
        have hlt : l<degrees D v := by simpa [L,cheap] using (Finset.mem_sdiff.mp hv).2
        exact hlt)
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have he : H.card=n-L.card := by simp [H,n,Finset.card_sdiff (Finset.subset_univ _)]
  have hL : L.card≤n := Finset.card_le_univ _
  have hmul : (l+1)*(n-L.card)+(l+1)*L.card = (l+1)*n := by
    rw [← Nat.mul_add,Nat.sub_add_cancel hL]
  have hn' : k≤n := hn
  have hmul₂ : l*(n-k)+k*l=l*n := by rw [Nat.mul_comm k l,← Nat.mul_add,Nat.sub_add_cancel hn']
  rw [he] at hh
  have hR : (l+1)*n=l*n+n := by rw [Nat.add_mul,one_mul]
  change n+l*(n-k) ≤ (l+1)*L.card
  omega

/-- If the number of low-degree coordinates exceeds the one-change volume
allowed by the redundancy, even a nonlinear code has gap at most 2ℓ. -/
theorem fixed_alphabet_ceiling (C : (M→A) → V→A) (l s : ℕ) (hA : 1<Fintype.card A)
    (hLocal : ∀ i, ∃ D : Finset V, D.card≤l ∧ Determines C D i)
    (hS : GapAt C s)
    (hBig :
      (Fintype.card V+l*(Fintype.card V-Fintype.card M))*(Fintype.card A-1) >
        (l+1)*((Fintype.card A)^(Fintype.card V-Fintype.card M)-1)) :
    s≤2*l := by
  classical
  choose D hsize hD using hLocal
  by_contra! hh
  have hp := weighted_packing C D hA hD s l hS hh
  have hl := (singleton_volume (degrees D) (Fintype.card A) l).trans hp
  have hn : Fintype.card M≤Fintype.card V := by
    have H := Fintype.card_le_of_injective C (local_injective C D hD)
    simp only [Fintype.card_fun] at H
    by_contra! hm
    exact (not_lt_of_ge H) (Nat.pow_lt_pow_right hA hm)
  have hc := cheap_card_bound D l hsize hn
  have h₁ := Nat.mul_le_mul_right (Fintype.card A-1) hc
  have hh₀ : (cheap (degrees D) l).card*(Fintype.card A-1) ≤
      (Fintype.card A)^(Fintype.card V-Fintype.card M)-1 := by omega
  have h₂ := Nat.mul_le_mul_left (l+1) hh₀
  rw [Nat.mul_assoc] at h₁
  exact (not_lt_of_ge (h₁.trans h₂)) hBig

#print axioms binomial_layer_volume
#print axioms fixed_alphabet_ceiling
end Unshardable
