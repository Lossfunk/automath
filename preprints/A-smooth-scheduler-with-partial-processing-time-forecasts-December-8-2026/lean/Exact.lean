import Cohort
import PairAverage

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer
variable {α : Type} [LinearOrder α]

def perfectCost (s I : Finset α) (x : α → ℝ) (X : ℝ) :=
  singletonTotal s x + (1/2)*orderedTotal I (fun i j => min (x i) (x j)) +
    orderedTotal (s\I) (fun i j => min (x i) (x j)) +
    ∑ j ∈ s\I, mixedForUnknown I x j X

theorem perfect_expected {s : Finset α} {n B : ℕ} (hs : s.card=n+2) (hB : B≤n)
    (x : α → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) (ha : Antitone x) {X : ℝ}
    (hX : 1≤X) (hX' : X≤51/50) :
    (∑ I ∈ s.powersetCard (B+1), perfectCost s I x X) / ((n+2).choose (B+1):ℝ) ≤
      (2-((B+1:ℕ):ℝ)/((n+2:ℕ):ℝ)) *
      (singletonTotal s x + (1/2)*orderedTotal s (fun i j => min (x i) (x j))) := by
  let p := fun i j => min (x i) (x j)
  let D := singletonTotal s x
  let P := (1/2)*orderedTotal s p
  let N : ℝ := ((n+2:ℕ):ℝ)
  let K : ℝ := ((B+1:ℕ):ℝ)
  let Z : ℝ := ((n+2).choose (B+1):ℝ)
  let f := fun (T : Finset α) (j : α) => mixedForUnknown (T.erase j) x j X
  have hZ : 0 < Z := by
    dsimp [Z]
    exact_mod_cast Nat.choose_pos (by omega : B+1≤n+2)
  have hM := mixed_total_bound s B x p f (fun T ht => exact_cohort
    (mem_powersetCard.mp ht).2 x (fun i hi => hx i ((mem_powersetCard.mp ht).1 hi)) ha hX hX')
  have hL : (∑ I ∈ s.powersetCard (B+1), ∑ j ∈ s\I, mixedForUnknown I x j X) =
      ∑ I ∈ s.powersetCard (B+1), ∑ j ∈ s\I, f (insert j I) j := by
    apply sum_congr rfl
    intro I _
    apply sum_congr rfl
    intro j hj
    have hj' := (mem_sdiff.mp hj).2
    simp [f,erase_insert hj']
  have hpair := choose_mixed_ratio n B hB
  have hone := choose_single_ratio n (B+1) (by omega)
  change ((n.choose B:ℝ)/Z) = K*(N-K)/(N*((n+1:ℕ):ℝ)) at hpair
  change (((n+1).choose (B+1):ℝ)/Z) = (N-K)/N at hone
  have hnm : ((n+1:ℕ):ℝ) = N-1 := by dsimp [N]; push_cast; ring
  rw [hnm] at hpair
  have hP : (∑ I ∈ s.powersetCard (B+1), ∑ j ∈ s\I, mixedForUnknown I x j X)/Z ≤
      2*(187/125)*(K*(N-K)/(N*(N-1)))*P+(901/1000)*((N-K)/N)*D := by
    rw [hL]
    have hm := div_le_div_of_nonneg_right hM hZ.le
    rw [hs,show n+2-2=n by omega,show n+2-1=n+1 by omega] at hm
    apply hm.trans
    apply le_of_eq
    unfold P D
    rw [add_div]
    calc
      _ = (187/125)*((n.choose B:ℝ)/Z)*orderedTotal s p +
          (901/1000)*(((n+1).choose (B+1):ℝ)/Z)*singletonTotal s x := by ring
      _ = _ := by rw [hpair,hone]; ring
  have hk := ordered_sample_average (s := s) (m := B+1) p (by omega) (by omega)
  have hu := complement_pair_average (s := s) (m := B+1) p (by omega) (by omega)
  rw [hs] at hk hu
  have hucast : ((n+2-(B+1):ℕ):ℝ) = N-K :=
    Nat.cast_sub (by omega : B+1≤n+2)
  rw [hucast] at hu
  have hK : (∑ I ∈ s.powersetCard (B+1), orderedTotal I p)/Z =
      K*(K-1)/(N*(N-1))*orderedTotal s p := hk
  have hU : (∑ I ∈ s.powersetCard (B+1), orderedTotal (s\I) p)/Z =
      (N-K)*(N-K-1)/(N*(N-1))*orderedTotal s p := hu
  have hcount : ∑ _ ∈ s.powersetCard (B+1), D = Z*D := by
    simp [nsmul_eq_mul,card_powersetCard,hs,Z]
  have hbase : ((Z*D)/Z) = D := by field_simp [hZ.ne']
  have hh : (∑ I ∈ s.powersetCard (B+1), perfectCost s I x X) / Z ≤
      aggregate N K D P (187/125) (901/1000) := by
    unfold perfectCost aggregate
    change (∑ I ∈ s.powersetCard (B+1),
      (D + (1/2)*orderedTotal I p + orderedTotal (s\I) p +
      ∑ j ∈ s\I, mixedForUnknown I x j X))/Z ≤ _
    simp only [sum_add_distrib, ← mul_sum, hcount,add_div,hbase]
    rw [show (1/2)*(∑ I ∈ s.powersetCard (B+1), orderedTotal I p)/Z =
      (1/2)*((∑ I ∈ s.powersetCard (B+1), orderedTotal I p)/Z) by ring,hK,hU]
    calc
      _ ≤ (D + (1/2)*(K*(K-1)/(N*(N-1))*orderedTotal s p) +
          (N-K)*(N-K-1)/(N*(N-1))*orderedTotal s p) +
            (2*(187/125)*(K*(N-K)/(N*(N-1)))*P+(901/1000)*((N-K)/N)*D) :=
        add_le_add_left hP _
      _ = _ := by unfold P; ring
  have hD : 0 ≤ D := sum_nonneg (fun i hi => hx i hi)
  have hP0 : 0 ≤ P := mul_nonneg (by norm_num)
    (sum_nonneg (fun i hi => sum_nonneg (fun j hj => le_min (hx i hi) (hx j (mem_erase.mp hj).2))))
  have hnk : K≤N := by dsimp [K,N]; exact_mod_cast (by omega : B+1≤n+2)
  exact hh.trans (consistency_arithmetic (by dsimp [N]; push_cast; linarith) (by dsimp [K]; positivity)
    hnk hD hP0 (by norm_num) (by norm_num))

#print axioms perfect_expected
end RankTransfer
