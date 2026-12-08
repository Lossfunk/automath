import OrdinalLocal
import OptimalExact

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.Ordinal
open RankTransfer RankTransfer.Optimal

variable {α : Type} [LinearOrder α]

def branchMixed (I : Finset α) (x : α → ℝ) (rr : Bool) (j : α) : ℝ :=
  ∑ i ∈ range I.card, ordCost I.card rr i (listSizes I x) (x j)

def ordMixed (I : Finset α) (x : α → ℝ) (j : α) : ℝ :=
  (3*branchMixed I x true j+13*branchMixed I x false j)/16

lemma ord_realize_deletion {B : ℕ} (hB : 3≤B) {T : Finset α} (hT : T.card=B+1)
    (x : α → ℝ) (rr : Bool) (j : Fin (B+1)) :
    branchMixed (T.erase (T.orderEmbOfFin hT j)) x rr (T.orderEmbOfFin hT j) =
      ∑ i ∈ range B, ordCost B rr i (deleted (listSizes T x) (j.val+1)) (listSizes T x (j.val+1)) := by
  let u := T.orderEmbOfFin hT j
  have hu : u ∈ T := orderEmbOfFin_mem T hT j
  have hcard : (T.erase u).card = B := by simp [card_erase_of_mem hu,hT]
  unfold branchMixed
  rw [show (T.erase (T.orderEmbOfFin hT j)).card=B from hcard]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hj : j.val < (ordered T).length := by simp [ordered,hT]
  have hj' : (ordered T)[j.val] = u := (orderEmbOfFin_apply T hT j).symm
  have hlen : ((ordered T).eraseIdx j.val).length = B := by
    have h := List.length_eraseIdx_add_one hj
    have he : (ordered T).length=B+1 := by simp [ordered,hT]
    omega
  have hd (r : ℕ) (hr1 : 1≤r) (hr : r≤B+1) :
      listSizes (T.erase u) x r = deleted (listSizes T x) (j.val+1) r := by
    by_cases hs : r≤B
    · have he : r-1+1=r := by omega
      rw [←he]
      unfold listSizes
      simpa only [hj'] using (ordered_delete_value x hj (by simpa [hlen] using (show r-1<B by omega)))
    · have he : r=B+1 := by omega
      subst r
      rw [sizes_zero hcard]
      unfold deleted
      rw [if_pos (by have h := j.isLt; omega),sizes_zero hT]
  have ho : listSizes T x (j.val+1) = x u := listSizes_eq hT x j
  have hc := cap_ge rr (m := B+1) (i := i) (by omega)
  change ordCost B rr i (listSizes (T.erase u) x) (x u) = _
  rw [←ho]
  by_cases h : rr=true ∧ i=0
  · rcases h with ⟨rfl,rfl⟩
    simp [ordCost, hd 1 (by omega) (by omega), hd 3 (by omega) (by omega)]
  · simp only [ordCost,h,if_false]
    rw [hd (i+1) (by omega) (by omega),
      hd (capped (B+1) rr i) (by omega) (min_le_left _ _)]

theorem ord_cohort {T : Finset α} {B : ℕ} (hB : 3≤B) (hT : T.card=B+1)
    (x : α → ℝ) (hx : ∀ i ∈ T, 0 ≤ x i) (ha : Antitone x) :
    (∑ j ∈ T, ordMixed (T.erase j) x j) ≤
      k*orderedTotal T (fun i j => min (x i) (x j)) +
      (2*k-2)*singletonTotal T x := by
  rw [← index_sum hT]
  unfold ordMixed
  simp_rw [ord_realize_deletion hB hT x]
  rw [Fin.sum_univ_eq_sum_range (fun j =>
      (3*(∑ i ∈ range B, ordCost B true i (deleted (listSizes T x) (j+1)) (listSizes T x (j+1))) +
       13*(∑ i ∈ range B, ordCost B false i (deleted (listSizes T x) (j+1)) (listSizes T x (j+1))))/16)]
  simp only [div_eq_mul_inv,←sum_mul,sum_add_distrib,←mul_sum]
  rw [←div_eq_mul_inv]
  rw [sum_comm (s := range (B+1)) (t := range B),
      sum_comm (s := range (B+1)) (t := range B),
      ← ordered_realize hT x hx ha, ← diagonal_realize hT x, ← envelope_eq']
  exact ord_delete_envelope _ hB _ (sizes_zero hT x)
    (fun i j hi hij hj => sizes_desc hT x hx ha hi hij hj)
    (fun i hi hj => sizes_nonneg hT x hx hi hj)

def ordinalCost (s I : Finset α) (x : α → ℝ) :=
  singletonTotal s x + (1/2)*orderedTotal I (fun i j => min (x i) (x j)) +
    orderedTotal (s\I) (fun i j => min (x i) (x j)) +
    ∑ j ∈ s\I, ordMixed I x j

theorem ordinal_sharp_expected {s : Finset α} {n B : ℕ} (hs : s.card=n+2) (hB : B≤n) (hThree : 3≤B+1)
    (x : α → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) (ha : Antitone x) :
    (∑ I ∈ s.powersetCard (B+1), ordinalCost s I x) / ((n+2).choose (B+1):ℝ) ≤
      sharpTarget ((n+2:ℕ):ℝ) ((B+1:ℕ):ℝ) *
      (singletonTotal s x + (1/2)*orderedTotal s (fun i j => min (x i) (x j))) := by
  let p := fun i j => min (x i) (x j)
  let D := singletonTotal s x
  let P := (1/2)*orderedTotal s p
  let N : ℝ := ((n+2:ℕ):ℝ)
  let K : ℝ := ((B+1:ℕ):ℝ)
  let Z : ℝ := ((n+2).choose (B+1):ℝ)
  let f := fun (T : Finset α) (j : α) => ordMixed (T.erase j) x j
  have hZ : 0 < Z := by
    dsimp [Z]
    exact_mod_cast Nat.choose_pos (by omega : B+1≤n+2)
  have hM := opt_mixed_total_bound s B x p f (fun T ht => ord_cohort (by omega)
    (mem_powersetCard.mp ht).2 x (fun i hi => hx i ((mem_powersetCard.mp ht).1 hi)) ha)
  have hL : (∑ I ∈ s.powersetCard (B+1), ∑ j ∈ s\I, ordMixed I x j) =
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
  have hP : (∑ I ∈ s.powersetCard (B+1), ∑ j ∈ s\I, ordMixed I x j)/Z ≤
      2*k*(K*(N-K)/(N*(N-1)))*P+(2*k-2)*((N-K)/N)*D := by
    rw [hL]
    have hm := div_le_div_of_nonneg_right hM hZ.le
    rw [hs,show n+2-2=n by omega,show n+2-1=n+1 by omega] at hm
    apply hm.trans
    apply le_of_eq
    unfold P D
    rw [add_div]
    calc
      _ = k*((n.choose B:ℝ)/Z)*orderedTotal s p +
          (2*k-2)*(((n+1).choose (B+1):ℝ)/Z)*singletonTotal s x := by ring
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
  have hh : (∑ I ∈ s.powersetCard (B+1), ordinalCost s I x) / Z ≤
      aggregate N K D P k (2*k-2) := by
    unfold ordinalCost aggregate
    change (∑ I ∈ s.powersetCard (B+1),
      (D + (1/2)*orderedTotal I p + orderedTotal (s\I) p +
      ∑ j ∈ s\I, ordMixed I x j))/Z ≤ _
    simp only [sum_add_distrib, ← mul_sum, hcount,add_div,hbase]
    rw [show (1/2)*(∑ I ∈ s.powersetCard (B+1), orderedTotal I p)/Z =
      (1/2)*((∑ I ∈ s.powersetCard (B+1), orderedTotal I p)/Z) by ring,hK,hU]
    calc
      _ ≤ (D + (1/2)*(K*(K-1)/(N*(N-1))*orderedTotal s p) +
          (N-K)*(N-K-1)/(N*(N-1))*orderedTotal s p) +
            (2*k*(K*(N-K)/(N*(N-1)))*P+(2*k-2)*((N-K)/N)*D) :=
        add_le_add_left hP _
      _ = _ := by unfold P; ring
  have hD : 0 ≤ D := sum_nonneg (fun i hi => hx i hi)
  have hP0 : 0 ≤ P := mul_nonneg (by norm_num)
    (sum_nonneg (fun i hi => sum_nonneg (fun j hj => le_min (hx i hi) (hx j (mem_erase.mp hj).2))))
  have hnk : K≤N-1 := by
    rw [← hnm]
    dsimp [K]
    exact_mod_cast (by omega : B+1≤n+1)
  exact hh.trans (sharp_aggregate (by dsimp [N]; push_cast; linarith) (by dsimp [K]; positivity)
    hnk hD)

#print axioms ordinal_sharp_expected
end RankTransfer.Ordinal
