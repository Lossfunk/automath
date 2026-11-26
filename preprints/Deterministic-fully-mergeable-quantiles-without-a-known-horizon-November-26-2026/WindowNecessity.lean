import CapacityObstruction
import Mathlib.Order.ConditionallyCompleteLattice.Finset

open Filter Finset
open scoped BigOperators Topology
namespace CompatibleCompactor

def noBadWindow (B : ℕ → ℕ) (δ : ℝ) : Prop :=
  ∀ a L : ℕ, (∑ i ∈ range L, 1/(B (a+i):ℝ)) ≤ 1 →
             (∑ i ∈ range L, 1/(B (a+i):ℝ)) ≤ δ

/-- If accuracy forbids all exact bad windows, a monotone integral capacity
sequence must have summable reciprocals. -/
theorem windows_force_summability (B : ℕ → ℕ) (hB : ∀ h, 0 < B h)
    (hmon : Monotone B) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hwin : noBadWindow B δ) : Summable (fun h => 1/(B h:ℝ)) := by
  have hy : 0 < 1-δ := by linarith
  have hp (i : ℕ) : 0 < (B i:ℝ) := by exact_mod_cast hB i
  have hsmall : ∃ a, 1/(B a:ℝ) ≤ 1-δ := by
    by_contra! h
    obtain ⟨N,hN⟩ := exists_nat_ge (1/(1-δ))
    have hBN (a : ℕ) : B a ≤ N := by
      have h' := (lt_div_iff₀ (hp a)).mp (h a)
      have h'' : (B a:ℝ) < 1/(1-δ) := (lt_div_iff₀ hy).mpr (by simpa [mul_comm] using h')
      exact_mod_cast h''.le.trans hN
    have hsub : Set.range B ⊆ Set.Iic N := by
      rintro _ ⟨a,rfl⟩
      exact hBN a
    have hfin : (Set.range B).Finite := (Set.finite_Iic N).subset hsub
    have hne : (Set.range B).Nonempty := Set.range_nonempty B
    obtain ⟨a,ha⟩ := hne.csSup_mem hfin
    have hc (i : ℕ) : B (a+i) = B a := le_antisymm
      (ha ▸ le_csSup hfin.bddAbove (Set.mem_range_self _))
      (hmon (by omega))
    have hs : (∑ i ∈ range (B a), 1/(B (a+i):ℝ)) = 1 := by
      simp_rw [hc]
      rw [sum_const,card_range,nsmul_eq_mul,mul_one_div_cancel (hp a).ne']
    have H := hwin a (B a) (by rw [hs])
    rw [hs] at H
    linarith
  obtain ⟨a,ha⟩ := hsmall
  have H (i : ℕ) : 1/(B (a+i):ℝ) ≤ 1-δ := by
    apply le_trans _ ha
    have hm : (B a:ℝ) ≤ B (a+i) := by exact_mod_cast hmon (by omega : a ≤ a+i)
    exact one_div_le_one_div_of_le (hp a) hm
  have ht (L : ℕ) : (∑ i ∈ range L, 1/(B (a+i):ℝ)) ≤ δ := by
    induction L with
    | zero => simpa using hδ
    | succ L ih =>
      apply hwin
      rw [sum_range_succ]
      linarith only [ih,H L]
  have hs : Summable (fun i => 1/(B (a+i):ℝ)) :=
    summable_of_sum_range_le (fun i => (div_pos zero_lt_one (hp (a+i))).le) ht
  exact (summable_nat_add_iff a).mp (by simpa only [Nat.add_comm] using hs)

#print axioms windows_force_summability
end CompatibleCompactor
