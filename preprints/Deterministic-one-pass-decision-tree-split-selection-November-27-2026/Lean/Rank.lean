import Mathlib.Algebra.BigOperators.Ring.Finset
import Dyadic
namespace MergeableSplit
open scoped BigOperators
open Finset

variable {h : ℕ} {R : Type*} [Fintype R]
def total (w : R→ℕ) : ℕ := ∑ i,w i
def counter (w : R→ℕ) (a : R→Node h) (v : Node h) : ℕ := ∑ i,if a i=v then w i else 0
def truePrefix (x : R→Fin (2^h)) (w : R→ℕ) (j : ℕ) : ℕ := ∑ i,if (x i).val<j then w i else 0
def estimate (c : Node h→ℕ) (j : ℕ) : ℕ := ∑ v,if hi v≤j then c v else 0
def valid (x : R→Fin (2^h)) (a : R→Node h) : Prop :=
  ∀ i, lo (a i)≤(x i).val ∧ (x i).val<hi (a i)

theorem bucket_sum (w : R→ℕ) (a : R→Node h) (p : Node h→Prop) [DecidablePred p] :
    (∑ v : Node h, if p v then counter w a v else 0) = ∑ i,if p (a i) then w i else 0 := by
  classical
  unfold counter
  have hA (v : Node h) :
      (if p v then ∑ i, (if a i=v then w i else 0) else 0) =
        ∑ i, (if a i=v ∧ p v then w i else 0) := by
    by_cases hv : p v <;> simp [hv]
  simp_rw [hA]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (a i)]
  · simp
  · intro b _ hb
    have hb' : a i≠b := Ne.symm hb
    simp [hb']
  · simp

theorem total_counter (w : R→ℕ) (a : R→Node h) : (∑ v,counter w a v)=total w := by
  simpa [total] using bucket_sum w a (fun _=>True)

def crossing {h : ℕ} (j : ℕ) : Finset (Node h) :=
  univ.filter (fun v => lo v<j ∧ j<hi v)

theorem crossing_card {h : ℕ} (j : ℕ) : (crossing (h:=h) j).card≤h := by
  have hh : (crossing (h:=h) j).card≤(range h).card := by
    apply Finset.card_le_card_of_injOn depth
    · intro v hv
      exact mem_range.mpr (crossing_internal (mem_filter.mp hv).2)
    · intro u hu v hv he
      exact unique_at_depth he (mem_filter.mp hu).2 (mem_filter.mp hv).2
  simpa using hh

theorem rank_bounds (x : R→Fin (2^h)) (w : R→ℕ) (a : R→Node h) (hv : valid x a)
    (K j : ℕ) (hcap : ∀ v, depth v<h → K*counter w a v≤total w) :
    estimate (counter w a) j ≤ truePrefix x w j ∧
    K * (truePrefix x w j - estimate (counter w a) j) ≤ h * total w := by
  have he : estimate (counter w a) j = ∑ i, if hi (a i)≤j then w i else 0 :=
    bucket_sum w a (fun v=>hi v≤j)
  have hb : estimate (counter w a) j≤truePrefix x w j := by
    rw [he,truePrefix]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi' : hi (a i)≤j
    · have hx := (hv i).2.trans_le hi'
      simp [hi',hx]
    · simp [hi']
  refine ⟨hb,?_⟩
  have hmiss : truePrefix x w j ≤ estimate (counter w a) j + ∑ v∈crossing j,counter w a v := by
    have hc : (∑ v∈crossing j,counter w a v)=
      ∑ i,if lo (a i)<j ∧ j<hi (a i) then w i else 0 := by
      rw [crossing,Finset.sum_filter]
      exact bucket_sum w a (fun v=>lo v<j ∧ j<hi v)
    rw [he,hc,← Finset.sum_add_distrib,truePrefix]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi' : (x i).val<j
    · by_cases hj : hi (a i)≤j
      · simp [hi',hj]
      · have hh : lo (a i)<j ∧ j<hi (a i) := ⟨(hv i).1.trans_lt hi',lt_of_not_ge hj⟩
        simp [hi',hj,hh]
    · simp [hi']
  calc
    K * (truePrefix x w j-estimate (counter w a) j)
        ≤ K*(∑ v∈crossing j,counter w a v) := Nat.mul_le_mul_left _ (by omega)
    _ = ∑ v∈crossing j,K*counter w a v := Finset.mul_sum ..
    _ ≤ ∑ _v∈crossing (h:=h) j,total w := by
      apply Finset.sum_le_sum
      intro v hv'
      exact hcap v (crossing_internal (mem_filter.mp hv').2)
    _ ≤ h*total w := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (crossing_card j)

#print axioms rank_bounds
end MergeableSplit
