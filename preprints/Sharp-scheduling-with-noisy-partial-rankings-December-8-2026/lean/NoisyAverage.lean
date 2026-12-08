import OrdinalExact

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.NoisyOrdinal
open RankTransfer RankTransfer.Optimal
variable {α : Type} [DecidableEq α]

theorem smooth_mixed_total_bound (s : Finset α) (B : ℕ) (c : α → ℝ) (p e : α → α → ℝ)
    (f : Finset α → α → ℝ)
    (h : ∀ T ∈ s.powersetCard (B+2), (∑ j ∈ T, f T j) ≤
      k*orderedTotal T p+(2*k-2)*singletonTotal T c+18*orderedTotal T e) :
    (∑ I ∈ s.powersetCard (B+1), ∑ j ∈ s \ I, f (insert j I) j) ≤
      k*((s.card-2).choose B : ℝ)*orderedTotal s p+
      (2*k-2)*((s.card-1).choose (B+1) : ℝ)*singletonTotal s c+
      18*((s.card-2).choose B : ℝ)*orderedTotal s e := by
  rw [deletion_double_count]
  calc
    _ ≤ ∑ T ∈ s.powersetCard (B+2), (k*orderedTotal T p+(2*k-2)*singletonTotal T c+18*orderedTotal T e) :=
      sum_le_sum h
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib, ←mul_sum,←mul_sum,←mul_sum,
        sum_orderedTotal,sum_singletonTotal,sum_orderedTotal]
      ring

def costWithMixed (s I : Finset α) (x : α → ℝ) (e : α → α → ℝ) (f : Finset α → α → ℝ) : ℝ :=
  singletonTotal s x + (1/2)*orderedTotal I (fun i j => min (x i) (x j)) +
  orderedTotal (s\I) (fun i j => min (x i) (x j)) +
  orderedTotal I e + ∑ j ∈ s\I, f I j

theorem noisy_expected_of_cohort {s : Finset α} {n B : ℕ} (hs : s.card=n+2) (hB : B≤n)
    (x : α → ℝ) (hx : ∀ i ∈ s, 0≤x i) (e : α → α → ℝ) (f : Finset α → α → ℝ)
    (hh : ∀ T ∈ s.powersetCard (B+2), (∑ j ∈ T, f (T.erase j) j) ≤
      k*orderedTotal T (fun i j => min (x i) (x j))+(2*k-2)*singletonTotal T x+18*orderedTotal T e) :
    (∑ I ∈ s.powersetCard (B+1), costWithMixed s I x e f) / ((n+2).choose (B+1):ℝ) ≤
      sharpTarget ((n+2:ℕ):ℝ) ((B+1:ℕ):ℝ) *
      (singletonTotal s x + (1/2)*orderedTotal s (fun i j => min (x i) (x j))) +
      ((((B+1:ℕ):ℝ)*B+18*((B+1:ℕ):ℝ)*((n+1-B:ℕ):ℝ))/
         (((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ)))*orderedTotal s e := by
  let p := fun i j => min (x i) (x j)
  let D := singletonTotal s x
  let P := (1/2)*orderedTotal s p
  let W := orderedTotal s e
  let N : ℝ := ((n+2:ℕ):ℝ)
  let K : ℝ := ((B+1:ℕ):ℝ)
  let Z : ℝ := ((n+2).choose (B+1):ℝ)
  let A := K*(N-K)/(N*(N-1))
  let G := (N-K)/N
  have hZ : 0<Z := by
    dsimp [Z]
    exact_mod_cast Nat.choose_pos (show B+1≤n+2 by omega)
  have hN1 : ((n+1:ℕ):ℝ)=N-1 := by dsimp [N]; push_cast; ring
  have hK1 : (B:ℝ)=K-1 := by dsimp [K]; push_cast; ring
  have hNK : (((n+1-B:ℕ):ℝ))=N-K := by
    rw [Nat.cast_sub (show B≤n+1 by omega)]
    dsimp [N,K]
    push_cast
    ring
  have hK_N : K≤N-1 := by rw [←hN1]; dsimp [K]; exact_mod_cast (show B+1≤n+1 by omega)
  have hM := smooth_mixed_total_bound s B x p e (fun T j => f (T.erase j) j) hh
  have hL : (∑ I ∈ s.powersetCard (B+1), ∑ j ∈ s\I, f (erase (insert j I) j) j) =
      ∑ I ∈ s.powersetCard (B+1), ∑ j ∈ s\I, f I j := by
    apply sum_congr rfl
    intro I _
    apply sum_congr rfl
    intro j hj
    rw [erase_insert (mem_sdiff.mp hj).2]
  change (∑ I ∈ s.powersetCard (B+1), ∑ j ∈ s\I,f (erase (insert j I) j) j) ≤ _ at hM
  rw [hL,hs,show n+2-2=n by omega,show n+2-1=n+1 by omega] at hM
  have hpair := choose_mixed_ratio n B hB
  have hone := choose_single_ratio n (B+1) (by omega)
  change ((n.choose B:ℝ)/Z) = K*(N-K)/(N*((n+1:ℕ):ℝ)) at hpair
  change (((n+1).choose (B+1):ℝ)/Z) = G at hone
  rw [hN1] at hpair
  have hP : (∑ I ∈ s.powersetCard (B+1), ∑ j ∈ s\I, f I j)/Z ≤
      2*k*A*P+(2*k-2)*G*D+18*A*W := by
    apply (div_le_div_of_nonneg_right hM hZ.le).trans_eq
    rw [add_div,add_div]
    have h1 : (n.choose B:ℝ) = Z*A := by
      apply (div_eq_iff hZ.ne').mp at hpair
      rw [hpair]
      unfold A
      ring
    have h2 : ((n+1).choose (B+1):ℝ)=Z*G := by
      apply (div_eq_iff hZ.ne').mp at hone
      rw [hone,mul_comm]
    rw [h1,h2]
    unfold P D W
    field_simp [hZ.ne']
    ring
  have hk : (∑ I ∈ s.powersetCard (B+1), orderedTotal I p)/Z=
        K*(K-1)/(N*(N-1))*orderedTotal s p := by
    have h := ordered_sample_average (s := s) (m := B+1) p (by omega) (by omega)
    rwa [hs] at h
  have he : (∑ I ∈ s.powersetCard (B+1), orderedTotal I e)/Z=
        K*(K-1)/(N*(N-1))*W := by
    have h := ordered_sample_average (s := s) (m := B+1) e (by omega) (by omega)
    rwa [hs] at h
  have hu : (∑ I ∈ s.powersetCard (B+1), orderedTotal (s\I) p)/Z=
        (N-K)*(N-K-1)/(N*(N-1))*orderedTotal s p := by
    have h := complement_pair_average (s := s) (m := B+1) p (by omega) (by omega)
    rw [hs,Nat.cast_sub (show B+1≤n+2 by omega)] at h
    exact h
  have hcount : ∑ _ ∈ s.powersetCard (B+1), D = Z*D := by
    simp [nsmul_eq_mul,card_powersetCard,hs,Z]
  have hbase : (Z*D)/Z=D := by field_simp [hZ.ne']
  have hcost : (∑ I ∈ s.powersetCard (B+1), costWithMixed s I x e f) / Z ≤
      aggregate N K D P k (2*k-2) + (K*(K-1)/(N*(N-1))+18*A)*W := by
    unfold costWithMixed
    change (∑ I ∈ s.powersetCard (B+1), (D+(1/2)*orderedTotal I p+
      orderedTotal (s\I) p+orderedTotal I e+∑ j ∈ s\I, f I j))/Z ≤ _
    simp only [sum_add_distrib,←mul_sum,hcount,add_div,hbase]
    rw [show (1/2)*(∑ I ∈ s.powersetCard (B+1), orderedTotal I p)/Z =
      (1/2)*((∑ I ∈ s.powersetCard (B+1),orderedTotal I p)/Z) by ring,hk,hu,he]
    calc
      _ ≤ (D+(1/2)*(K*(K-1)/(N*(N-1))*orderedTotal s p)+
       (N-K)*(N-K-1)/(N*(N-1))*orderedTotal s p+K*(K-1)/(N*(N-1))*W)+
         (2*k*A*P+(2*k-2)*G*D+18*A*W) := add_le_add_left hP _
      _ = _ := by unfold aggregate P A G; ring
  have hD : 0≤D := sum_nonneg (fun i hi => hx i hi)
  have hb := sharp_aggregate (P := P) (show 1<N by dsimp [N]; push_cast; linarith) (show 0≤K by positivity) hK_N hD
  apply hcost.trans
  apply (add_le_add_right hb _).trans_eq
  rw [hK1,hN1,hNK]
  unfold A
  congr 1
  ring

#print axioms noisy_expected_of_cohort
end RankTransfer.NoisyOrdinal
