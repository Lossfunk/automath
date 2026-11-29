import Optimum
import Mathlib.Tactic.NormNum

open Finset
open scoped BigOperators
namespace Unshardable
universe u v

lemma balanced_total (k r : ℕ) (hr : 0<r) : balancedTop (k+r) r r=k+r := by
  unfold balancedTop
  rw [min_eq_right (Nat.mod_lt _ hr).le]
  have h := Nat.mod_add_div (k+r) r
  omega

lemma exists_threshold_at (k r t : ℕ) (ht : 0<t) (htn : t≤k+r) (hr : 0<r) :
    ∃ a, 1≤a ∧ a≤r ∧ t≤balancedTop (k+r) r a ∧
      balancedTop (k+r) r (a-1)<t := by
  let P (a : ℕ) := t≤balancedTop (k+r) r a
  have hp : P r := by dsimp [P]; rw [balanced_total k r hr]; omega
  have hn : ∃ a, P a := ⟨r,hp⟩
  let a := Nat.find hn
  have ha := Nat.find_spec hn
  have har : a≤r := Nat.find_min' hn hp
  have hpos : 0<a := by
    by_contra! h
    have hz : a=0 := by omega
    change P a at ha
    rw [hz] at ha
    simp [P,balancedTop] at ha
    omega
  refine ⟨a,hpos,har,ha,?_⟩
  exact Nat.lt_of_not_ge (Nat.find_min hn (show a-1<a by omega))

lemma exists_threshold (k r : ℕ) (hk : 2≤k) (hr : 0<r) :
    ∃ a, 1≤a ∧ a≤r ∧ k-1≤balancedTop (k+r) r a ∧
      balancedTop (k+r) r (a-1)<k-1 :=
  exists_threshold_at k r (k-1) (by omega) (by omega) hr

lemma integral_redundancy_threshold (c r : ℕ) (hc : 0<c) (hr : 0<r) (hk : 2≤c*r) :
    let k := c*r
    let a := (k-1+c)/(c+1)
    1≤a ∧ a≤r ∧ k-1≤balancedTop (k+r) r a ∧
      balancedTop (k+r) r (a-1)<k-1 := by
  intro k a
  have hB (x : ℕ) : balancedTop (k+r) r x=x*(c+1) := by
    have hd : k/r=c := by dsimp [k]; exact Nat.mul_div_cancel _ hr
    have hm : k%r=0 := by simp [k]
    rw [balanced_at_rate _ _ _ hr,hd,hm,_root_.min_zero,add_zero,Nat.mul_add,Nat.mul_one]
  have low : a*(c+1) ≤ k-1+c := by
    have h := Nat.div_mul_le_self (k-1+c) (c+1)
    exact h
  have up : k-1+c < (a+1)*(c+1) := by
    exact (Nat.div_lt_iff_lt_mul (by omega : 0<c+1)).mp (show a<a+1 by omega)
  rw [Nat.add_mul,one_mul] at up
  change 2≤k at hk
  have ha : 0<a := by
    by_cases hz : a=0
    · rw [hz,zero_mul,zero_add] at up
      omega
    · exact Nat.pos_of_ne_zero hz
  have har : a≤r := by
    by_cases H : a≤r
    · exact H
    · have hlt : r+1≤a := Nat.succ_le_of_lt (Nat.lt_of_not_ge H)
      have hs := Nat.mul_le_mul_right (c+1) hlt
      rw [Nat.add_mul,one_mul,Nat.mul_add,Nat.mul_one,Nat.mul_comm r c] at hs
      change k+r+(c+1) ≤ a*(c+1) at hs
      omega
  have hm : (a-1)*(c+1)+(c+1)=a*(c+1) := by
    rw [← Nat.succ_mul,show (a-1).succ=a by omega]
  rw [hB,hB]
  exact ⟨ha,har,by omega,by omega⟩

/-- Simultaneous universal converse and matching linear MDS construction at
every positive redundancy. The converse ranges over all equal-alphabet codes. -/
theorem locality_two_optimum (k r : ℕ) (hk : 2≤k) (hr : 0<r) :
    ∃ a, 1≤a ∧ a≤r ∧ k-1≤balancedTop (k+r) r a ∧
      balancedTop (k+r) r (a-1)<k-1 ∧
      (∀ (A : Type u) [Fintype A], 1<Fintype.card A →
        ∀ (C : (Fin k → A) → Fin (k+r) → A) (s : ℕ),
          LocalityTwo C → GapAt C s → s≤a+1) ∧
      (∀ (F : Type v) [Field F] [Fintype F], requestCount (k+r) k<Fintype.card F →
        ∃ C : (Input k r → F) →ₗ[F] (Block k r → F),
          LocalityTwo C ∧ MDS C ∧ (∀ s, GapAt C s↔s≤a+1)) := by
  obtain ⟨a,ha,har,ht,hprev⟩ := exists_threshold k r hk hr
  refine ⟨a,ha,har,ht,hprev,?_,?_⟩
  · intro A _ hA C s hl hg
    apply locality_two_converse C hA (by simpa using (show 1≤k by omega)) hl hg a ha
    · simp [show k+r-k=r by omega,har]
    · simpa [show k+r-k=r by omega] using ht
  · intro F _ _ hq
    exact exact_tradeoff k r a hk hr ha har ht hprev hq

theorem high_rate_optimum (c r : ℕ) (hc : 0<c) (hr : 0<r) (hk : 2≤c*r) :
    let k := c*r
    let a := (k-1+c)/(c+1)
    (∀ (A : Type u) [Fintype A], 1<Fintype.card A →
      ∀ (C : (Fin k → A) → Fin (k+r) → A) (s : ℕ),
        LocalityTwo C → GapAt C s → s≤a+1) ∧
    (∀ (F : Type v) [Field F] [Fintype F], requestCount (k+r) k<Fintype.card F →
      ∃ C : (Input k r → F) →ₗ[F] (Block k r → F),
        LocalityTwo C ∧ MDS C ∧ (∀ s, GapAt C s↔s≤a+1)) := by
  intro k a
  obtain ⟨ha,har,ht,hprev⟩ := integral_redundancy_threshold c r hc hr hk
  constructor
  · intro A _ hA C s hl hg
    apply locality_two_converse C hA (by change 2≤k at hk; simpa using (show 1≤k by omega))
      hl hg a ha
    · simpa [show k+r-k=r by omega] using har
    · simpa [show k+r-k=r by omega] using ht
  · intro F _ _ hq
    exact exact_tradeoff k r a hk hr ha har ht hprev hq

example : let k:=1024; let r:=64; let a:=(k-1+16)/(16+1)
    a+1=62 ∧ balancedTop (k+r) r (a-1)<k-1 ∧ k-1≤balancedTop (k+r) r a := by
  decide

#print axioms integral_redundancy_threshold
#print axioms locality_two_optimum
#print axioms high_rate_optimum
end Unshardable
