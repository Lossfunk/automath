import ProductFlags
import DecisionTree
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped BigOperators
namespace Leaderboard
variable {U C S : Type*} [DecidableEq U] [DecidableEq C]

abbrev Query (U C : Type*) := U × C × C

def watched (a : C) : List (Query U C × Bool) → Finset U
  | [] => ∅
  | (q,_) :: p =>
    if a = q.2.1 ∨ a = q.2.2 then insert q.1 (watched a p) else watched a p

theorem watch_mem {a : C} {p : List (Query U C × Bool)} {qb : Query U C × Bool}
    (hm : qb ∈ p) (ha : a = qb.1.2.1 ∨ a = qb.1.2.2) : qb.1.1 ∈ watched a p := by
  induction p with
  | nil => simp at hm
  | cons x p ih =>
      obtain rfl | hm := List.mem_cons.mp hm
      · simp [watched, ha]
      · by_cases h : a = x.1.2.1 ∨ a = x.1.2.2
        · exact (by simpa [watched, h] using (show qb.1.1 = x.1.1 ∨ qb.1.1 ∈ watched a p from Or.inr (ih hm)))
        · simpa [watched, h] using ih hm

theorem watch_count [Fintype C] (p : List (Query U C × Bool)) :
    (∑ a : C, (watched a p).card) ≤ 2 * p.length := by
  induction p with
  | nil => simp [watched]
  | cons qb p ih =>
      have hx (a : C) : (watched a (qb :: p)).card ≤ (watched a p).card +
          (if a = qb.1.2.1 then 1 else 0) + (if a = qb.1.2.2 then 1 else 0) := by
        by_cases h : a = qb.1.2.1 ∨ a = qb.1.2.2
        · simp only [watched, if_pos h]
          have hi := Finset.card_insert_le qb.1.1 (watched a p)
          rcases h with h | h
          · rw [if_pos h]
            omega
          · rw [if_pos h]
            omega
        · have h₁ : a ≠ qb.1.2.1 := fun h₁ => h (Or.inl h₁)
          have h₂ : a ≠ qb.1.2.2 := fun h₂ => h (Or.inr h₂)
          simp [watched, h, h₁, h₂]
      have hs := Finset.sum_le_sum (s := (Finset.univ : Finset C)) (fun a _ => hx a)
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hs
      simp only [List.length_cons]
      omega

def promoted [DecidableEq C] (base : C → ℕ) (a x : C) : ℕ :=
  if x = a then 0 else base x + 1

theorem promoted_injective (base : C → ℕ) (hb : Function.Injective base) (a : C) :
    Function.Injective (promoted base a) := by
  intro x y h
  by_cases hx : x = a <;> by_cases hy : y = a <;> simp [promoted, hx, hy] at h
  · exact hx.trans hy.symm
  · exact hb h

def nullOracle (base : C → ℕ) (q : Query U C) : Bool :=
  decide (base q.2.1 < base q.2.2)

def alternativeOracle (base : C → ℕ) (a : C) (flags : U → Bool) (q : Query U C) : Bool :=
  if flags q.1 then nullOracle (promoted base a) q else nullOracle base q

theorem promotion_off_watched (base : C → ℕ) (a : C) (flags : U → Bool)
    (t : QueryTree (Query U C) (Finset C))
    (hflags : ∀ u ∈ watched a (t.trace (nullOracle base)), flags u = false) :
    t.run (alternativeOracle base a flags) = t.run (nullOracle base) := by
  apply QueryTree.run_eq_of_trace_agree
  intro qb hm
  by_cases ha : a = qb.1.2.1 ∨ a = qb.1.2.2
  · simp [alternativeOracle, hflags _ (watch_mem hm ha)]
  · have h₁ : qb.1.2.1 ≠ a := fun h => ha (Or.inl h.symm)
    have h₂ : qb.1.2.2 ≠ a := fun h => ha (Or.inr h.symm)
    cases hf : flags qb.1.1 <;> simp [alternativeOracle, nullOracle, promoted, hf, h₁, h₂]

variable [Fintype U]

def omission (L : ℝ) (base : C → ℕ) (a : C) (t : QueryTree (Query U C) (Finset C)) : ℝ :=
  eventMass (flagWeight L) (fun flags => a ∉ t.run (alternativeOracle base a flags))

theorem omission_from_watch (L : ℝ) (hL : 0 ≤ L) (h1 : L ≤ 1) (base : C → ℕ) (a : C)
    (t : QueryTree (Query U C) (Finset C)) :
    (if a ∉ t.run (nullOracle base) then 1 else 0) -
      L * ((watched a (t.trace (nullOracle base))).card : ℝ) ≤ omission L base a t := by
  by_cases ha : a ∉ t.run (nullOracle base)
  · rw [if_pos ha]
    apply (bernoulli_lower hL h1 _).trans
    rw [← all_false_mass L]
    apply eventMass_mono (flagWeight L) (flagWeight_nonneg hL h1)
    intro flags hf
    simpa only [promotion_off_watched base a flags t hf] using ha
  · rw [if_neg ha, zero_sub]
    apply le_trans (neg_nonpos.mpr (by positivity))
    apply Finset.sum_nonneg
    intro flags _
    split_ifs
    · exact flagWeight_nonneg hL h1 _
    · exact le_rfl

variable [Fintype C]

theorem omission_sum_from_count (L : ℝ) (hL : 0 ≤ L) (h1 : L ≤ 1) (base : C → ℕ)
    (t : QueryTree (Query U C) (Finset C)) (k Q : ℕ)
    (hk : (t.run (nullOracle base)).card = k) (hQ : (t.trace (nullOracle base)).length ≤ Q) :
    (Fintype.card C : ℝ) - (k:ℝ) - 2*L*(Q:ℝ) ≤ ∑ a : C, omission L base a t := by
  classical
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset C)) (fun a _ => omission_from_watch L hL h1 base a t)
  have hn : (∑ a : C, (if a ∉ t.run (nullOracle base) then (1:ℝ) else 0)) =
      (Fintype.card C : ℝ) - (k:ℝ) := by
    rw [Finset.sum_ite]
    simp [Finset.filter_not, Finset.card_sdiff, Finset.subset_univ, hk, Nat.cast_sub
      (hk ▸ Finset.card_le_univ _)]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hn] at hs
  have hcount : (∑ a : C, ((watched a (t.trace (nullOracle base))).card : ℝ)) ≤ (2:ℝ)*(Q:ℝ) := by
    exact_mod_cast (watch_count (t.trace (nullOracle base))).trans (Nat.mul_le_mul_left 2 hQ)
  have hh := mul_le_mul_of_nonneg_left hcount hL
  linarith only [hs, hh]

/-- For any finite randomized adaptive protocol, some promoted two-ballot population
makes it omit the promoted candidate with mass at least 1-k/m-2LQ/m. -/
theorem total_budget_omission [Nonempty C] [Fintype S] (L : ℝ) (hL : 0 ≤ L) (h1 : L ≤ 1)
    (base : C → ℕ) (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (hw1 : (∑ s, w s) = 1)
    (t : S → QueryTree (Query U C) (Finset C)) (k Q : ℕ)
    (hk : ∀ s, ((t s).run (nullOracle base)).card = k)
    (hQ : ∀ s, ((t s).trace (nullOracle base)).length ≤ Q) :
    ∃ a : C, 1 - (k:ℝ)/(Fintype.card C : ℝ) - 2*L*(Q:ℝ)/(Fintype.card C : ℝ) ≤
      ∑ s, w s * omission L base a (t s) := by
  classical
  let m : ℝ := Fintype.card C
  let g (a : C) : ℝ := ∑ s, w s * omission L base a (t s)
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hs : m - (k:ℝ) - 2*L*(Q:ℝ) ≤ ∑ a, g a := by
    have h := Finset.sum_le_sum (fun s (_ : s ∈ (Finset.univ : Finset S)) =>
      mul_le_mul_of_nonneg_left (omission_sum_from_count L hL h1 base (t s) k Q
        (hk s) (hQ s)) (hw s))
    rw [← Finset.sum_mul, hw1, one_mul] at h
    simp only [g, ← Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset C))]
    exact h
  have hav : 1 - (k:ℝ)/m - 2*L*(Q:ℝ)/m = (m - (k:ℝ) - 2*L*(Q:ℝ))/m := by
    field_simp [hm.ne']
  change ∃ a, 1 - (k:ℝ)/m - 2*L*(Q:ℝ)/m ≤ g a
  rw [hav]
  by_contra! h
  have hh := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := C))
    (fun a _ => h a)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  change (∑ a, g a) < m * ((m - (k:ℝ) - 2*L*(Q:ℝ))/m) at hh
  rw [mul_comm m, div_mul_cancel₀ _ hm.ne'] at hh
  exact (not_lt_of_ge hs) hh

def ballot (base : C → ℕ) (a : C) (flag : Bool) : C → ℕ :=
  if flag then promoted base a else base

omit [Fintype C] in
theorem ballot_injective (base : C → ℕ) (hb : Function.Injective base) (a : C) (flag : Bool) :
    Function.Injective (ballot base a flag) := by
  cases flag
  · exact hb
  · exact promoted_injective base hb a

def blockingMass (L : ℝ) (base : C → ℕ) (a : C) (W : Finset C) : ℝ :=
  eventMass (coin L) (fun b => ∀ x ∈ W, ballot base a b a < ballot base a b x)

omit [Fintype C] in
theorem promoted_blocks (L : ℝ) (hL : 0 ≤ L) (h1 : L ≤ 1) (base : C → ℕ)
    (a : C) (W : Finset C) (ha : a ∉ W) : L ≤ blockingMass L base a W := by
  have hc (b : Bool) : 0 ≤ coin L b := by cases b <;> simp [coin, hL, sub_nonneg.mpr h1]
  have htrue : eventMass (coin L) (fun b => b = true) = L := by
    classical
    simp [eventMass, Fintype.sum_bool, coin]
  calc
    L = eventMass (coin L) (fun b => b = true) := htrue.symm
    _ ≤ _ := ?_
  apply eventMass_mono _ hc
  intro b hb x hx
  have hxa : x ≠ a := fun h => ha (h ▸ hx)
  simp [hb, ballot, promoted, hxa]

omit [Fintype C] in
theorem blocks_iff_omitted (L : ℝ) (hL : 0 ≤ L) (h1 : L ≤ 1) (base : C → ℕ)
    (a : C) (W : Finset C) :
    (a ∉ W ∧ L ≤ blockingMass L base a W) ↔ a ∉ W :=
  ⟨And.left, fun ha => ⟨ha, promoted_blocks L hL h1 base a W ha⟩⟩

/-- Some two-ranking i.i.d. population makes a capped adaptive protocol miss an
L-blocking challenger with the stated probability. Only the null query budget is used. -/
theorem total_budget_blocking [Nonempty C] [Fintype S] (L : ℝ) (hL : 0 ≤ L) (h1 : L ≤ 1)
    (base : C → ℕ) (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (hw1 : (∑ s, w s) = 1)
    (t : S → QueryTree (Query U C) (Finset C)) (k Q : ℕ)
    (hk : ∀ s, ((t s).run (nullOracle base)).card = k)
    (hQ : ∀ s, ((t s).trace (nullOracle base)).length ≤ Q) :
    ∃ a : C, 1 - (k:ℝ)/(Fintype.card C : ℝ) - 2*L*(Q:ℝ)/(Fintype.card C : ℝ) ≤
      ∑ s, w s * eventMass (flagWeight L) (fun flags =>
        let W := (t s).run (alternativeOracle base a flags)
        a ∉ W ∧ L ≤ blockingMass L base a W) := by
  obtain ⟨a, ha⟩ := total_budget_omission L hL h1 base w hw hw1 t k Q hk hQ
  refine ⟨a, ?_⟩
  simpa only [blocks_iff_omitted L hL h1 base a, omission] using ha

/-- Constant-confidence specialization for m named candidates, ranked without ties.
For a target γ/k, choose L = 2γ/k, so the budget inequality is Q ≤ mk/(16γ). -/
theorem total_budget_quarter [Fintype S] {m : ℕ} (hm : 0 < m) (L : ℝ)
    (hL : 0 ≤ L) (h1 : L ≤ 1) (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (hw1 : (∑ s, w s) = 1)
    (t : S → QueryTree (Query U (Fin m)) (Finset (Fin m))) (k Q : ℕ)
    (hk : ∀ s, ((t s).run (nullOracle Fin.val)).card = k)
    (hQ : ∀ s, ((t s).trace (nullOracle Fin.val)).length ≤ Q)
    (hmk : 2*k ≤ m) (hb : 8*L*(Q:ℝ) ≤ (m:ℝ)) :
    ∃ a : Fin m, (∀ b, Function.Injective (ballot Fin.val a b)) ∧
      1/4 ≤ ∑ s, w s * eventMass (flagWeight L) (fun flags =>
        let W := (t s).run (alternativeOracle Fin.val a flags)
        a ∉ W ∧ L ≤ blockingMass L Fin.val a W) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨a, ha⟩ := total_budget_blocking L hL h1 Fin.val w hw hw1 t k Q hk hQ
  simp only [Fintype.card_fin] at ha
  refine ⟨a, fun b => ballot_injective Fin.val Fin.val_injective a b, ?_⟩
  apply le_trans _ ha
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hmkr : 2*(k:ℝ) ≤ (m:ℝ) := by exact_mod_cast hmk
  have hₖ : (k:ℝ)/(m:ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ hm').mpr
    linarith
  have hq : (2*L*(Q:ℝ))/(m:ℝ) ≤ 1/4 := by
    apply (div_le_iff₀ hm').mpr
    linarith
  linarith only [hₖ, hq]

end Leaderboard
#print axioms Leaderboard.total_budget_omission
#print axioms Leaderboard.total_budget_blocking
#print axioms Leaderboard.total_budget_quarter
