import PrefixQuantile

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.NoisyOrdinal

def gone (R : ℕ → ℕ) (j i : ℕ) : ℕ := if j≤i then R (i+1) else R i

lemma gone_shorts (R : ℕ → ℕ) (j x : ℕ) :
    shorts (gone R j) x = removedBit (shorts R x) j := by
  funext i
  unfold shorts gone removedBit
  split_ifs <;> rfl

lemma gone_cap {R : ℕ → ℕ} {n L : ℕ} (hR : ∀ j<n, R j≤L) (j k : ℕ) (hk : k<n-1) :
    gone R j k≤L := by
  unfold gone
  split_ifs <;> apply hR <;> omega

def observed (n L : ℕ) (R h : ℕ → ℕ) (i j : ℕ) := quantile L (gone R j) i (h i)
def nominal (n L : ℕ) (R h : ℕ → ℕ) (i j : ℕ) := quantile L (gone R j) (n-1) (h i)

theorem actual_clock_overshoot (n K : ℕ) (v : ℕ → ℝ)
    (hv0 : v 0=0) (hv : Monotone v)
    (R h : ℕ → ℕ) (hR : ∀ j<n, R j≤n)
    (hK : K≤n-1)
    (hstep : ∀ i j, i≤j → j<K → 0<h i → h i+(j-i)≤h j)
    (hd : ∀ i<K, h i≤i ∧ (0<h i → n-h i≤6*(i+1-h i))) :
    (∑ i ∈ range K, ∑ j ∈ range n,
       (min (v (observed n n R h i j)) (v (R j))-
        min (v (nominal n n R h i j)) (v (R j)))) ≤
      6*(∑ j ∈ range n, ∑ i ∈ range j, max (v (R i)-v (R j)) 0) := by
  let w := fun i => v (i+1)-v i
  have hw : ∀ i<n, 0≤w i := fun i _ => sub_nonneg.mpr (hv (by omega))
  have H (P : ℕ → ℕ) (i h : ℕ) (hi : h≤i) (hP : ∀ j<i, P j≤n) :
       quantile n P i h≤n := by
    have ht := mem_range.mp (mem_filter.mp (quantile_mem hi hP)).1
    omega
  have hr : ∀ j∈range n, val n w (R j)=v (R j) :=
    fun j hj => val_recover v hv0 _ (hR j (mem_range.mp hj))
  have hobs (i : ℕ) (hi : i<K) (j : ℕ) : val n w (observed n n R h i j) =
      v (observed n n R h i j) := by
    apply val_recover v hv0
    exact H _ _ _ (hd i hi).1 (fun k hk => gone_cap hR j k (by omega))
  have hnom (i : ℕ) (hi : i<K) (j : ℕ) : val n w (nominal n n R h i j) =
      v (nominal n n R h i j) := by
    apply val_recover v hv0
    have hhi := (hd i hi).1
    exact H _ _ _ (by omega) (gone_cap hR j)
  have hell : ∀ i<K, ∀ j<n, nominal n n R h i j≤observed n n R h i j := by
    intro i hi j hj
    exact observed_over_full (by omega) (hd i hi).1 (gone_cap hR j)
  have hthreshold : ∀ i<K, ∀ j<n, ∀ x<n, x<observed n n R h i j → x<R j →
       nominal n n R h i j≤x → badClock (shorts R x) n h i j := by
    intro i hi j hj x hx ho hjlong hq
    have hh := (hd i hi).1
    have hb : shorts R x j=false := by simp [shorts,not_le.mpr hjlong]
    have hprev := (lt_quantile_iff (L := n) hh (fun k hk => gone_cap hR j k (by omega))).mp ho
    have hfull := (quantile_le_iff (L := n) (show h i≤n-1 by omega) (gone_cap hR j)).mp hq
    rw [gone_shorts] at hprev hfull
    have ht := deletion_count (shorts R x) j (n-1)
    have hj' : j≤n-1 := by omega
    simp [hb,hj',show n-1+1=n by omega] at ht
    exact ⟨hb,by omega,hfull.trans_eq ht,hprev⟩
  have main := clock_overshoot_total n K n w hw R h (observed n n R h) (nominal n n R h)
    (by omega) hstep hd hell hthreshold
  have hleft : (∑ i ∈ range K, ∑ j ∈ range n,
       (min (val n w (observed n n R h i j)) (val n w (R j))-
        min (val n w (nominal n n R h i j)) (val n w (R j)))) =
       ∑ i ∈ range K, ∑ j ∈ range n,
       (min (v (observed n n R h i j)) (v (R j))-
        min (v (nominal n n R h i j)) (v (R j))) := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [hobs i (mem_range.mp hi),hnom i (mem_range.mp hi),hr j hj]
  have hright : wInv n n w R = ∑ j ∈ range n, ∑ i ∈ range j, max (v (R i)-v (R j)) 0 := by
    unfold wInv
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro i hi
    rw [hr j hj,hr i (mem_range.mpr ((mem_range.mp hi).trans (mem_range.mp hj)))]
  rwa [hleft,hright] at main

#print axioms actual_clock_overshoot
end RankTransfer.NoisyOrdinal
