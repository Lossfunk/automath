import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace CovarianceCut
variable {I : Type*} [Fintype I]

def row (C : I → I → ℝ) (i : I) := ∑ j, C i j

def qform (C : I → I → ℝ) (z : I → ℝ) := ∑ i, ∑ j, z i * z j * C i j

theorem laplacian (C : I → I → ℝ) (z : I → ℝ)
    (symm : ∀ i j, C i j = C j i) :
    qform C z =
      (∑ i, row C i * z i ^ 2) + (∑ i, ∑ j, (-C i j) * (z i - z j)^2) / 2 := by
  have hrow : (∑ i, row C i * z i ^ 2) = ∑ i, ∑ j, C i j * z i ^ 2 := by
    simp only [row, Finset.sum_mul]
  have hcol : (∑ i, ∑ j, C i j * z j ^ 2) = ∑ i, ∑ j, C i j * z i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [symm j i]
  have hexpand : (∑ i, ∑ j, (-C i j) * (z i - z j)^2) =
      - (∑ i, ∑ j, C i j * z i ^ 2) - (∑ i, ∑ j, C i j * z j ^ 2) + 2 * qform C z := by
    simp only [qform, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hrow, hexpand, hcol]
  ring

def weight [DecidableEq I] (C : I → I → ℝ) (i j : I) : ℝ :=
  if i = j then 0 else -C i j

theorem laplacian_weights [DecidableEq I] (C : I → I → ℝ) (z : I → ℝ)
    (symm : ∀ i j, C i j = C j i) :
    qform C z =
      (∑ i, row C i * z i ^ 2) + (∑ i, ∑ j, weight C i j * (z i - z j)^2) / 2 := by
  rw [laplacian C z symm]
  congr 2
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    by_cases h : i = j
    · subst j
      simp [weight]
    · simp [weight, h]

noncomputable def cut [DecidableEq I] (C : I → I → ℝ) (s : I → Bool) : ℝ :=
  (∑ i, ∑ j, if s i ≠ s j then weight C i j else 0) / 2

def endpoint (s : Bool) : ℝ := if s then 1 else -1

theorem centered_endpoint [DecidableEq I] (C : I → I → ℝ) (s : I → Bool)
    (symm : ∀ i j, C i j = C j i) :
    qform C (fun i => endpoint (s i)) = (∑ i, row C i) + 4 * cut C s := by
  have hr : (∑ i, row C i * endpoint (s i)^2) = ∑ i, row C i := by
    exact Finset.sum_congr rfl fun i _ => by cases s i <;> simp [endpoint]
  have hsq : (∑ i, ∑ j, weight C i j * (endpoint (s i) - endpoint (s j))^2) =
     4 * ∑ i, ∑ j, if s i ≠ s j then weight C i j else 0 := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      cases s i <;> cases s j <;> simp [endpoint] <;> ring
  rw [laplacian_weights _ _ symm, hr, hsq, cut]
  ring

def rawEndpoint (s : Bool) : ℝ := if s then 2 else 0

theorem raw_endpoint [DecidableEq I] (C : I → I → ℝ) (s : I → Bool)
    (symm : ∀ i j, C i j = C j i) :
    qform C (fun i => rawEndpoint (s i)) =
      4 * ((∑ i, if s i then row C i else 0) + cut C s) := by
  have hr : (∑ i, row C i * rawEndpoint (s i)^2) =
      4 * ∑ i, if s i then row C i else 0 := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by cases s i <;> simp [rawEndpoint]; ring
  have hsq : (∑ i, ∑ j, weight C i j * (rawEndpoint (s i) - rawEndpoint (s j))^2) =
     4 * ∑ i, ∑ j, if s i ≠ s j then weight C i j else 0 := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      cases s i <;> cases s j <;> simp [rawEndpoint] <;> ring
  rw [laplacian_weights _ _ symm, hr, hsq, cut]
  ring

theorem coordinate_average [DecidableEq I] (C : I → I → ℝ) (z : I → ℝ) (i : I) :
    (qform C (fun j => z j + (if j = i then 1 else 0)) +
     qform C (fun j => z j - (if j = i then 1 else 0))) / 2 =
    qform C z + C i i := by
  have hone : (∑ j, ∑ k, if j = i ∧ k = i then C i i else 0) = C i i := by
    simp [ite_and]
  apply (div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)).2
  rw [mul_comm _ (2 : ℝ), ← hone]
  simp only [qform, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
    by_cases hj : j = i <;> by_cases hk : k = i
    · subst j; subst k; simp; ring
    · simp [hj, hk]; ring
    · simp [hj, hk]; ring
    · simp [hj, hk]; ring

theorem ternary_rounding [DecidableEq I] (C : I → I → ℝ)
    (diag : ∀ i, 0 ≤ C i i) (mid : ℝ) (z : I → ℝ)
    (hz : ∀ i, z i = mid - 1 ∨ z i = mid ∨ z i = mid + 1) :
    ∃ w : I → ℝ, (∀ i, w i = mid - 1 ∨ w i = mid + 1) ∧ qform C z ≤ qform C w := by
  have H (S : Finset I) : ∀ v : I → ℝ,
      (∀ i, v i = mid - 1 ∨ v i = mid ∨ v i = mid + 1) →
      (∀ i ∉ S, v i = mid - 1 ∨ v i = mid + 1) →
      ∃ w : I → ℝ, (∀ i, w i = mid - 1 ∨ w i = mid + 1) ∧ qform C v ≤ qform C w := by
    induction S using Finset.induction_on with
    | empty =>
      intro v _ hv
      exact ⟨v, fun i => hv i (Finset.not_mem_empty i), le_rfl⟩
    | @insert i S hi ih =>
      intro v hv hout
      by_cases hm : v i = mid
      · let a : I → ℝ := fun j => v j + (if j = i then 1 else 0)
        let b : I → ℝ := fun j => v j - (if j = i then 1 else 0)
        have va : ∀ j, a j = mid - 1 ∨ a j = mid ∨ a j = mid + 1 := by
          intro j
          by_cases hj : j = i
          · subst j; exact Or.inr (Or.inr (by simp [a, hm]))
          · simpa [a, hj] using hv j
        have vb : ∀ j, b j = mid - 1 ∨ b j = mid ∨ b j = mid + 1 := by
          intro j
          by_cases hj : j = i
          · subst j; exact Or.inl (by simp [b, hm])
          · simpa [b, hj] using hv j
        have hoa : ∀ j ∉ S, a j = mid - 1 ∨ a j = mid + 1 := by
          intro j hj
          by_cases he : j = i
          · subst j; exact Or.inr (by simp [a, hm])
          · simpa [a, he] using hout j (by simp [he, hj])
        have hob : ∀ j ∉ S, b j = mid - 1 ∨ b j = mid + 1 := by
          intro j hj
          by_cases he : j = i
          · subst j; exact Or.inl (by simp [b, hm])
          · simpa [b, he] using hout j (by simp [he, hj])
        have havg : (qform C a + qform C b) / 2 = qform C v + C i i :=
          coordinate_average C v i
        by_cases ha : qform C v ≤ qform C a
        · obtain ⟨w,hw,ha'⟩ := ih a va hoa
          exact ⟨w,hw,ha.trans ha'⟩
        · obtain ⟨w,hw,hb'⟩ := ih b vb hob
          exact ⟨w,hw,le_trans (by linarith [diag i]) hb'⟩
      · apply ih v hv
        intro j hj
        by_cases he : j = i
        · subst j
          rcases hv i with e | e | e
          · exact Or.inl e
          · exact (hm e).elim
          · exact Or.inr e
        · exact hout j (by simp [he, hj])
  exact H Finset.univ z hz (by simp)

#print axioms ternary_rounding
#print axioms laplacian
#print axioms centered_endpoint
#print axioms raw_endpoint
end CovarianceCut
