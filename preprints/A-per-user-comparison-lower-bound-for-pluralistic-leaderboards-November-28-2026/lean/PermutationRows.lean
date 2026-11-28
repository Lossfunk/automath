import RankWeights
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
open scoped Polynomial BigOperators
namespace Leaderboard

/-- Insert the first label at rank k, preserving the relative ranks of every old label. -/
def insertRow {n : ℕ} (k : Fin (n+1)) (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv' 0).trans (p.optionCongr.trans (finSuccEquiv' k).symm)

@[simp] theorem insertRow_zero {n : ℕ} (k : Fin (n+1)) (p : Equiv.Perm (Fin n)) :
    insertRow k p 0 = k := by
  simp [insertRow, finSuccEquiv'_at, finSuccEquiv'_symm_none]

@[simp] theorem insertRow_succ {n : ℕ} (k : Fin (n+1)) (p : Equiv.Perm (Fin n)) (x : Fin n) :
    insertRow k p x.succ = k.succAbove (p x) := by
  unfold insertRow
  rw [Equiv.trans_apply]
  have hx : x.succ = (0 : Fin (n+1)).succAbove x := by simp
  rw [hx, finSuccEquiv'_succAbove]
  simp [finSuccEquiv'_symm_some]

def deleteRow {n : ℕ} (p : Equiv.Perm (Fin (n+1))) : Equiv.Perm (Fin n) :=
  ((finSuccEquiv' 0).symm.trans (p.trans (finSuccEquiv' (p 0)))).removeNone

@[simp] theorem delete_insert {n : ℕ} (k : Fin (n+1)) (p : Equiv.Perm (Fin n)) :
    deleteRow (insertRow k p) = p := by
  simp [deleteRow, insertRow, finSuccEquiv'_at, finSuccEquiv'_symm_none, Equiv.trans_assoc]
  rw [← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.refl_trans, Equiv.removeNone_optionCongr]

theorem insert_delete {n : ℕ} (p : Equiv.Perm (Fin (n+1))) :
    insertRow (p 0) (deleteRow p) = p := by
  apply Equiv.ext
  intro x
  refine Fin.cases ?_ (fun y => ?_) x
  · simp
  · rw [insertRow_succ]
    let e := (finSuccEquiv' 0).symm.trans (p.trans (finSuccEquiv' (p 0)))
    have hz : e none = none := by simp [e, finSuccEquiv'_at, finSuccEquiv'_symm_none]
    have hy : e (some y) ≠ none := fun h => Option.some_ne_none _ (e.injective (h.trans hz.symm))
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hy
    have hd : some (e.removeNone y) = e (some y) :=
      Equiv.removeNone_some _ ⟨b, hb⟩
    have he : e (some y) = finSuccEquiv' (p 0) (p y.succ) := by
      simp [e, finSuccEquiv'_symm_some]
    have hh := congrArg (finSuccEquiv' (p 0)).symm (hd.trans he)
    simpa [e, deleteRow, finSuccEquiv'_symm_some] using hh

def insertRowEquiv (n : ℕ) : (Fin (n+1) × Equiv.Perm (Fin n)) ≃ Equiv.Perm (Fin (n+1)) where
  toFun z := insertRow z.1 z.2
  invFun p := (p 0, deleteRow p)
  left_inv := by rintro ⟨k,p⟩; simp
  right_inv := insert_delete

/-- A law for strict labeled orderings; j names the number below the challenger. -/
def rowMass (μ : ℝ[X] →ₗ[ℝ] ℝ) (n : ℕ) (a : Fin (n+1)) (p : Equiv.Perm (Fin (n+1))) : ℝ :=
  rankWeight μ n (p a).val / (n.factorial : ℝ)

theorem insertRow_mass_sum (μ : ℝ[X] →ₗ[ℝ] ℝ) (n : ℕ) (a : Fin (n+1))
    (p : Equiv.Perm (Fin (n+1))) :
    (∑ k : Fin (n+2), rowMass μ (n+1) a.succ (insertRow k p)) = rowMass μ n a p := by
  let j := p a
  have hj : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
  simp only [rowMass, insertRow_succ]
  change (∑ k : Fin (n+2), rankWeight μ (n+1) (k.succAbove j).val / ↑(n+1).factorial) =
    rankWeight μ n j.val / ↑n.factorial
  have hsplit (k : Fin (n+2)) : (k.succAbove j).val =
      if k ≤ j.castSucc then j.val+1 else j.val := by
    by_cases hk : k ≤ j.castSucc
    · rw [Fin.succAbove_of_le_castSucc _ _ hk, if_pos hk, Fin.val_succ]
    · rw [Fin.succAbove_of_castSucc_lt _ _ (lt_of_not_ge hk), if_neg hk, Fin.coe_castSucc]
  simp_rw [hsplit, apply_ite (rankWeight μ (n+1)), ite_div]
  rw [Finset.sum_ite]
  have h₁ : (Finset.univ.filter fun k : Fin (n+2) => k ≤ j.castSucc) = Finset.Iic j.castSucc := by
    ext k; simp
  have h₂ : (Finset.univ.filter fun k : Fin (n+2) => ¬ k ≤ j.castSucc) = Finset.Ioi j.castSucc := by
    ext k; simp
  rw [h₁, h₂, Finset.sum_const, Finset.sum_const, Fin.card_Iic, Fin.card_Ioi]
  simp only [Fin.coe_castSucc, nsmul_eq_mul]
  have hidx : n+1+1-1-j.val = n+1-j.val := by omega
  rw [hidx, Nat.factorial_succ, Nat.cast_mul]
  have h := rankWeight_deletion μ hj
  have hN : ((n+1 : ℕ):ℝ) ≠ 0 := by positivity
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, add_comm, ← h]
  exact mul_div_mul_left _ _ hN

/-- Pushforward of the law after deleting label zero. This proves true distributional
consistency on strict orders, not just the one-dimensional insertion rank recurrence. -/
theorem deleteRow_pushforward (μ : ℝ[X] →ₗ[ℝ] ℝ) (n : ℕ) (a : Fin (n+1))
    (g : Equiv.Perm (Fin (n+1)) → ℝ) :
    (∑ p : Equiv.Perm (Fin (n+2)), rowMass μ (n+1) a.succ p * g (deleteRow p)) =
    ∑ p : Equiv.Perm (Fin (n+1)), rowMass μ n a p * g p := by
  classical
  rw [← Equiv.sum_comp (insertRowEquiv (n+1))]
  rw [Fintype.sum_prod_type_right]
  simp only [insertRowEquiv, Equiv.coe_fn_mk, delete_insert]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_mul, insertRow_mass_sum]

theorem deleteRow_order {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (x y : Fin n) :
    p x.succ < p y.succ ↔ deleteRow p x < deleteRow p y := by
  conv_lhs =>
    rw [← insert_delete p]
    simp only [insertRow_succ]
  exact Fin.succAbove_lt_succAbove_iff

/-- If the challenger is deleted, the remaining rankings are uniform, regardless of the
challenger's insertion law. The right side deliberately allows a nonnormalized μ. -/
theorem deleteChallenger_pushforward (μ : ℝ[X] →ₗ[ℝ] ℝ) (n : ℕ)
    (g : Equiv.Perm (Fin n) → ℝ) :
    (∑ p : Equiv.Perm (Fin (n+1)), rowMass μ n 0 p * g (deleteRow p)) =
    ∑ p : Equiv.Perm (Fin n), (μ 1 / (n.factorial : ℝ)) * g p := by
  classical
  rw [← Equiv.sum_comp (insertRowEquiv n), Fintype.sum_prod_type_right]
  simp only [insertRowEquiv, Equiv.coe_fn_mk, delete_insert, rowMass, insertRow_zero]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_mul]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range, rankWeight_sum]

def relabelRow {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun p := σ.trans p
  invFun p := σ.symm.trans p
  left_inv p := by dsimp; rw [← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.refl_trans]
  right_inv p := by dsimp; rw [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]

theorem rowMass_relabel (μ : ℝ[X] →ₗ[ℝ] ℝ) (n : ℕ)
    (σ : Equiv.Perm (Fin (n+1))) (a : Fin (n+1)) (p : Equiv.Perm (Fin (n+1))) :
    rowMass μ n a (relabelRow σ p) = rowMass μ n (σ a) p := rfl

theorem rowMass_total (μ : ℝ[X] →ₗ[ℝ] ℝ) (n : ℕ) (a : Fin (n+1)) :
    (∑ p : Equiv.Perm (Fin (n+1)), rowMass μ n a p) = μ 1 := by
  rw [← Equiv.sum_comp (relabelRow (Equiv.swap a 0))]
  have hh (p : Equiv.Perm (Fin (n + 1))) :
      rowMass μ n a ((Equiv.swap a 0).trans p) = rowMass μ n 0 p := by
    simp [rowMass]
  change (∑ p : Equiv.Perm (Fin (n+1)), rowMass μ n a ((Equiv.swap a 0).trans p)) = μ 1
  simp_rw [hh]
  have h := deleteChallenger_pushforward μ n (fun _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul] at h
  rw [h, mul_div_left_comm, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), mul_one]

/-- The insertion rank is sampled according to rankWeight; the conditional
law of the ordinary ordering is uniform. -/
theorem rowRank_marginal (μ : ℝ[X] →ₗ[ℝ] ℝ) (n : ℕ) (a : Fin (n+1))
    (g : Fin (n+1) → ℝ) :
    (∑ p : Equiv.Perm (Fin (n+1)), rowMass μ n a p * g (p a)) =
      ∑ j : Fin (n+1), rankWeight μ n j.val * g j := by
  classical
  rw [← Equiv.sum_comp (relabelRow (Equiv.swap a 0))]
  have h₁ (p : Equiv.Perm (Fin (n+1))) : relabelRow (Equiv.swap a 0) p a = p 0 := by
    simp [relabelRow]
  simp only [h₁, rowMass]
  rw [← Equiv.sum_comp (insertRowEquiv n), Fintype.sum_prod_type]
  simp only [insertRowEquiv, Equiv.coe_fn_mk, insertRow_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← mul_assoc, mul_div_left_comm, div_self hf, mul_one]

def suffixEmbed (n : ℕ) : (q : ℕ) → Fin (n+1) ↪ Fin (n+q+1)
  | 0 => Function.Embedding.refl _
  | q+1 => (suffixEmbed n q).trans (Fin.succEmb (n+q+1))

def dropPrefix (n : ℕ) : (q : ℕ) → Equiv.Perm (Fin (n+q+1)) → Equiv.Perm (Fin (n+1))
  | 0, p => p
  | q+1, p => dropPrefix n q (deleteRow p)

theorem dropPrefix_order (n q : ℕ) (p : Equiv.Perm (Fin (n+q+1))) (x y : Fin (n+1)) :
    p (suffixEmbed n q x) < p (suffixEmbed n q y) ↔ dropPrefix n q p x < dropPrefix n q p y := by
  induction q with
  | zero => rfl
  | succ q ih =>
      exact (deleteRow_order p _ _).trans (ih (deleteRow p))

theorem dropPrefix_pushforward (μ : ℝ[X] →ₗ[ℝ] ℝ) (n q : ℕ) (a : Fin (n+1))
    (g : Equiv.Perm (Fin (n+1)) → ℝ) :
    (∑ p : Equiv.Perm (Fin (n+q+1)), rowMass μ (n+q) (suffixEmbed n q a) p * g (dropPrefix n q p)) =
      ∑ p : Equiv.Perm (Fin (n+1)), rowMass μ n a p * g p := by
  induction q with
  | zero => rfl
  | succ q ih =>
      exact (deleteRow_pushforward μ (n+q) (suffixEmbed n q a) (fun p => g (dropPrefix n q p))).trans ih

open Classical in
def alignEmbeddings {A B : Type*} [Fintype A] [Finite B] (e f : A ↪ B) : Equiv.Perm B :=
  (e.toEquivRange.symm.trans f.toEquivRange).extendSubtype

@[simp] theorem alignEmbeddings_apply {A B : Type*} [Fintype A] [Finite B] (e f : A ↪ B) (x : A) :
    alignEmbeddings e f (e x) = f x := by
  classical
  rw [alignEmbeddings, Equiv.extendSubtype_apply_of_mem _ _ ⟨x, rfl⟩]
  have hx : (⟨e x, ⟨x, rfl⟩⟩ : Set.range e) = e.toEquivRange x := rfl
  rw [hx, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

def restrictRow (n q : ℕ) (e : Fin (n+1) ↪ Fin (n+q+1)) (p : Equiv.Perm (Fin (n+q+1))) :
    Equiv.Perm (Fin (n+1)) :=
  dropPrefix n q (relabelRow (alignEmbeddings (suffixEmbed n q) e) p)

theorem restrictRow_order (n q : ℕ) (e : Fin (n+1) ↪ Fin (n+q+1))
    (p : Equiv.Perm (Fin (n+q+1))) (x y : Fin (n+1)) :
    p (e x) < p (e y) ↔ restrictRow n q e p x < restrictRow n q e p y := by
  unfold restrictRow
  simpa [relabelRow] using
    dropPrefix_order n q (relabelRow (alignEmbeddings (suffixEmbed n q) e) p) x y

theorem restrictRow_pushforward (μ : ℝ[X] →ₗ[ℝ] ℝ) (n q : ℕ)
    (e : Fin (n+1) ↪ Fin (n+q+1)) (a : Fin (n+1)) (g : Equiv.Perm (Fin (n+1)) → ℝ) :
    (∑ p : Equiv.Perm (Fin (n+q+1)), rowMass μ (n+q) (e a) p * g (restrictRow n q e p)) =
      ∑ p : Equiv.Perm (Fin (n+1)), rowMass μ n a p * g p := by
  let σ := alignEmbeddings (suffixEmbed n q) e
  have hσ : σ (suffixEmbed n q a) = e a := alignEmbeddings_apply _ _ _
  have h (p : Equiv.Perm (Fin (n+q+1))) : rowMass μ (n+q) (e a) p =
      rowMass μ (n+q) (suffixEmbed n q a) (relabelRow σ p) := by
    rw [rowMass_relabel, hσ]
  unfold restrictRow
  simp only [h]
  exact (Equiv.sum_comp (relabelRow σ)
    (fun p => rowMass μ (n+q) (suffixEmbed n q a) p * g (dropPrefix n q p))).trans
      (dropPrefix_pushforward μ n q a g)

end Leaderboard
#print axioms Leaderboard.deleteRow_pushforward
#print axioms Leaderboard.deleteChallenger_pushforward
#print axioms Leaderboard.rowMass_total
#print axioms Leaderboard.dropPrefix_pushforward
#print axioms Leaderboard.restrictRow_pushforward
#print axioms Leaderboard.rowRank_marginal
