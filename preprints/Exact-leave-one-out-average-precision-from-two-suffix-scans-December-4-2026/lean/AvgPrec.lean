import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace AvgPrec
open scoped BigOperators
open Finset

def pref (p : ℕ → ℚ) (i : ℕ) : ℚ := ∑ k ∈ range (i+1), p k

def weight (p cum n : ℚ) : ℚ := p*cum/n

def delete (p : ℕ → ℚ) (g : ℕ) (z : ℚ) (i : ℕ) :=
  p i - if i = g then z else 0

theorem prefix_delete (p : ℕ → ℚ) (g : ℕ) (z : ℚ) (i : ℕ) :
    pref (delete p g z) i = pref p i - (if g ≤ i then z else 0) := by
  unfold pref delete
  rw [sum_sub_distrib, sum_ite_eq']
  simp [Nat.lt_succ_iff]

theorem suffix_term (p P N z : ℚ) (hN : N ≠ 0) (hprev : N-1 ≠ 0) :
    weight p (P-z) (N-1) - weight p P N =
      p*(P-z*N)/(N*(N-1)) := by
  unfold weight
  field_simp
  ring

def raw (m : ℕ) (p n : ℕ → ℚ) : ℚ :=
  ∑ i ∈ range m, weight (p i) (pref p i) (pref n i)

def later (m g : ℕ) (p n : ℕ → ℚ) (z : ℚ) : ℚ :=
  ∑ i ∈ range m, if g < i then
    p i * (pref p i - z * pref n i) / (pref n i * (pref n i - 1)) else 0

theorem raw_delete (m g : ℕ) (p n : ℕ → ℚ) (z : ℚ) (hg : g < m)
    (h : ∀ i < m, g < i → pref n i ≠ 0 ∧ pref n i - 1 ≠ 0) :
    raw m (delete p g z) (delete n g 1) =
      raw m p n - weight (p g) (pref p g) (pref n g) +
      weight (p g-z) (pref p g-z) (pref n g-1) + later m g p n z := by
  have he : raw m (delete p g z) (delete n g 1) - raw m p n =
      (∑ i ∈ range m, if i = g then
        weight (p g-z) (pref p g-z) (pref n g-1) -
        weight (p g) (pref p g) (pref n g) else 0) +
      later m g p n z := by
    unfold raw later
    rw [← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [prefix_delete, prefix_delete]
    rcases lt_trichotomy i g with e | e | e
    · simp [delete, ne_of_lt e, not_le_of_gt e, not_lt_of_ge e.le]
    · subst i
      simp [delete]
    · obtain ⟨hn,hn'⟩ := h i (mem_range.mp hi) e
      simp only [delete, ne_of_gt e, if_false, sub_zero, e.le, if_true, e, zero_add]
      exact suffix_term _ _ _ _ hn hn'
  rw [sum_ite_eq', if_pos (mem_range.mpr hg)] at he
  calc
    _ = raw m p n + (raw m (delete p g z) (delete n g 1) - raw m p n) := by ring
    _ = _ := by rw [he]; ring

theorem suffix_recur (m g : ℕ) (p n : ℕ → ℚ) (z : ℚ) (hg : g+1 < m) :
    later m g p n z =
      p (g+1) * (pref p (g+1) - z * pref n (g+1)) /
        (pref n (g+1) * (pref n (g+1) - 1)) + later m (g+1) p n z := by
  let f i := p i * (pref p i - z * pref n i) /
    (pref n i * (pref n i - 1))
  have he : later m g p n z = later m (g+1) p n z +
      ∑ i ∈ range m, if i = g+1 then f (g+1) else 0 := by
    unfold later
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases e : i = g+1
    · simp [e, f]
    · have iff : g < i ↔ g+1 < i := by omega
      simp [iff,e]
  rw [he, sum_ite_eq', if_pos (mem_range.mpr hg)]
  simp [f, add_comm]

theorem suffix_last (m : ℕ) (p n : ℕ → ℚ) (z : ℚ) :
    later m (m-1) p n z = 0 := by
  unfold later
  apply sum_eq_zero
  intro i hi
  have : ¬ m-1 < i := by have := mem_range.mp hi; omega
  simp [this]

def ap (m : ℕ) (p n : ℕ → ℚ) := raw m p n / pref p (m-1)

theorem ap_delete (m g : ℕ) (p n : ℕ → ℚ) (z : ℚ) (hg : g < m)
    (h : ∀ i < m, g < i → pref n i ≠ 0 ∧ pref n i - 1 ≠ 0) :
    ap m (delete p g z) (delete n g 1) =
      (raw m p n - weight (p g) (pref p g) (pref n g) +
      weight (p g-z) (pref p g-z) (pref n g-1) + later m g p n z) /
      (pref p (m-1)-z) := by
  unfold ap
  rw [raw_delete m g p n z hg h, prefix_delete, if_pos (by omega : g ≤ m-1)]

theorem no_positive (m : ℕ) (p n : ℕ → ℚ) (hp : pref p (m-1) = 0) :
    ap m p n = 0 := by simp [ap,hp]

theorem gone_singleton (P : ℚ) : weight 0 P 0 = 0 := by simp [weight]

theorem grouped_cumulative {I : Type*} (rows : Finset I) (block : I → ℕ)
    (w : I → ℚ) (b : ℕ) :
    (∑ i ∈ rows, if block i ≤ b then w i else 0) =
      pref (fun j => ∑ i ∈ rows, if block i = j then w i else 0) b := by
  unfold pref
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq]
  simp [Nat.lt_succ_iff]

theorem pair_difference {m₁ m₂ g₁ g₂ : ℕ} {p₁ n₁ p₂ n₂ : ℕ → ℚ} {z a b : ℚ}
    (h₁ : ap m₁ (delete p₁ g₁ z) (delete n₁ g₁ 1) = a)
    (h₂ : ap m₂ (delete p₂ g₂ z) (delete n₂ g₂ 1) = b) :
    ap m₁ (delete p₁ g₁ z) (delete n₁ g₁ 1) -
    ap m₂ (delete p₂ g₂ z) (delete n₂ g₂ 1) = a-b := by rw [h₁,h₂]

#print axioms raw_delete
#print axioms suffix_recur
#print axioms suffix_last
#print axioms ap_delete
#print axioms no_positive
#print axioms grouped_cumulative
#print axioms pair_difference
end AvgPrec
