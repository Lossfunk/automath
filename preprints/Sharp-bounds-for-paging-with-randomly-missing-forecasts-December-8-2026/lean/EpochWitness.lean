import Offline
import Lower

open Finset
open scoped BigOperators
noncomputable section
namespace AutoMath.PassivePaging

lemma free_run_subset {k : ℕ} {S U : Finset ℕ} {xs : List ℕ}
    (h : DemandRun k S xs U 0) : xs.toFinset⊆S ∧ U⊆S := by
  obtain ⟨F,hF,hF'⟩ := seen_misses h
  have he : F=∅ := card_eq_zero.mp (by omega)
  rw [he,union_empty] at hF'
  exact ⟨subset_union_left.trans hF',subset_union_right.trans hF'⟩

-- All pinned pages are requested in the previous sweep. Even a policy
-- that discards pages on hits cannot add a page during a zero-miss sweep.
theorem erased_step_missing {k : ℕ} {S Q U : Finset ℕ} {xs : List ℕ}
    (h : DemandRun k S xs Q 0) (hdis : Disjoint xs.toFinset U)
    (hl : k<U.card+xs.toFinset.card) : ∃ q∈U,q∉Q := by
  obtain ⟨hp,hq⟩ := free_run_subset h
  obtain ⟨j,hj,hn⟩ := sweep_missing (run_initial_cap h) hp hdis hl
  exact ⟨j,hj,fun hh=>hn (hq hh)⟩

lemma harmonic_as_sum (n : ℕ) : harmonicRest n = ∑ i ∈ range n, 1/((i+2:ℕ):ℝ) := by
  induction n with
  | zero => simp [harmonicRest]
  | succ n ih => rw [harmonicRest,sum_range_succ,ih]

lemma harmonic_mono : Monotone harmonicRest := by
  apply monotone_nat_of_le_succ
  intro n
  rw [harmonicRest]
  exact le_add_of_nonneg_right (by positivity)

lemma harmonic_double (a : ℕ) (ha : 1≤a) :
    harmonicRest (a-1)+1/2≤harmonicRest (2*a-1) := by
  simp only [harmonic_as_sum]
  have he : 2*a-1=(a-1)+a := by omega
  rw [he,sum_range_add]
  apply add_le_add_left
  have hh : (∑ _ ∈ range a, (1:ℝ)/(2*a:ℕ))=1/2 := by
    simp [nsmul_eq_mul]
    have hp : (a:ℝ)≠0 := by exact_mod_cast (show a≠0 by omega)
    push_cast
    field_simp [hp]
  rw [←hh]
  apply sum_le_sum
  intro j hj
  have h := mem_range.mp hj
  have hp : (0:ℝ)<((a-1+j+2:ℕ):ℝ) := by positivity
  have hp' : ((a-1+j+2:ℕ):ℝ)≤((2*a:ℕ):ℝ) := by exact_mod_cast (show a-1+j+2≤2*a by omega)
  exact one_div_le_one_div_of_le hp hp'

theorem harmonic_at_scale (l L : ℕ) (hL : 2^l≤L+1) : (l:ℝ)/2≤harmonicRest L := by
  have h (m : ℕ) : (m:ℝ)/2≤harmonicRest (2^m-1) := by
    induction m with
    | zero => simp [harmonicRest]
    | succ m ih =>
      have hm : 1≤2^m := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero m (by decide))
      have hh := harmonic_double (2^m) hm
      rw [pow_succ,mul_comm (2^m)] 
      push_cast
      linarith
  exact (h l).trans (harmonic_mono (by omega))

theorem lower_at_scale (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (L ell : ℕ) (hL : 2≤L)
    (hsmall : p*((L^2:ℕ):ℝ)≤1/4) (hscale : 2^ell≤L+1) (d : ℕ)
    (sweep : List ℕ → ℕ) (cache : List ℕ → Finset ℕ) (U : Finset ℕ) (pre : List ℕ)
    (ok : Finset ℕ → List ℕ → Prop)
    (hnext : ∀ U pre, ok U pre → ∀ q∈U, ok (U.erase q) (q::pre))
    (hmiss : ∀ U pre, ok U pre → 1<U.card → sweep pre=0 → ∃ q∈U,q∉cache pre)
    (hsize : U.card=L+1) (hinit : ok U pre)
    (fullCost : Finset ℕ → ℝ) (hcost : ∀ S,0≤fullCost S)
    (hErased : revealCost sweep cache L U pre≤fullCost ∅) :
    (ell:ℝ)/4 ≤ avgMask p ((L+1)+L+L*(L+1)/2) d fullCost := by
  have h := epoch_harmonic_lower p hp hp1 L hL hsmall d sweep cache U pre ok hnext hmiss hsize hinit fullCost hcost hErased
  linarith [harmonic_at_scale ell L hscale]

#print axioms lower_at_scale
#print axioms erased_step_missing
end AutoMath.PassivePaging
