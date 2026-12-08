import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace HiddenCoupling
noncomputable section
open Classical

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev V (I : Type*) := I → ℝ × ℝ

def e (x : V I) (i : I) : ℝ := (x i).1^2 + (x i).2^2
def E (x : V I) : ℝ := ∑ i, e x i
def addLink (i : I) (x : V I) : V I :=
  fun j => if j = i then ((x j).1 + (x j).2/2, (x j).2 + (x j).1/2) else x j
def diff (x y : V I) : V I := fun i => ((x i).1 - (y i).1, (x i).2 - (y i).2)
def legal (ρ : ℝ) (truth reply : V I) : Prop :=
  E (diff reply truth) ≤ ρ^2 * E truth

omit [Fintype I] [DecidableEq I] in
theorem e_nonneg (x : V I) (i : I) : 0 ≤ e x i := add_nonneg (sq_nonneg _) (sq_nonneg _)
theorem E_nonneg (x : V I) : 0 ≤ E x := Finset.sum_nonneg fun i _ => e_nonneg x i

theorem link_floor (x : V I) (i : I) : E x / 4 ≤ E (addLink i x) := by
  unfold E
  rw [div_eq_mul_inv, Finset.sum_mul]
  norm_num
  apply Finset.sum_le_sum
  intro j _
  by_cases h : j = i
  · simp [e, addLink, h]
    nlinarith [sq_nonneg ((x i).1 + (x i).2)]
  · simp [e, addLink, h]
    nlinarith [sq_nonneg (x j).1, sq_nonneg (x j).2]

theorem link_deviation (x : V I) (i : I) : E (diff x (addLink i x)) = e x i / 4 := by
  unfold E
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [show (∑ j ∈ (Finset.univ : Finset I).erase i, e (diff x (addLink i x)) j) = 0 by
    apply Finset.sum_eq_zero
    intro j hj
    simp [e, diff, addLink, (Finset.mem_erase.mp hj).1]]
  simp [e, diff, addLink]
  ring

def cap (ρ : ℝ) (x : V I) : Finset I :=
  Finset.univ.filter fun i => e x i > ρ^2 * E x

def reply (ρ : ℝ) (i : I) (x : V I) : V I :=
  if i ∈ cap ρ x then addLink i x else x

theorem exact_legal (ρ : ℝ) (x : V I) : legal ρ x x := by
  unfold legal E
  simp [e, diff]
  exact mul_nonneg (sq_nonneg _) (E_nonneg x)

theorem reply_legal (ρ : ℝ) (i : I) (x : V I) : legal ρ (addLink i x) (reply ρ i x) := by
  unfold reply
  split
  · apply exact_legal
  · rename_i h
    have h' : e x i ≤ ρ^2 * E x := le_of_not_gt (by simpa [cap] using h)
    unfold legal
    rw [link_deviation]
    have hg := mul_le_mul_of_nonneg_left (link_floor x i) (sq_nonneg ρ)
    linarith

theorem cap_bound (ρ : ℝ) (x : V I) : ((cap ρ x).card : ℝ) * ρ^2 ≤ 1 := by
  by_cases h : E x = 0
  · have hc : cap ρ x = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro i hi
      have hf : e x i ≤ E x := Finset.single_le_sum (fun j _ => e_nonneg x j) (Finset.mem_univ i)
      have hg : ρ^2 * E x < e x i := by simpa [cap] using hi
      simp [h] at hg
      linarith
    simp [hc]
  · have he : 0 < E x := lt_of_le_of_ne (E_nonneg x) (Ne.symm h)
    have hc : (∑ _i ∈ cap ρ x, ρ^2 * E x) ≤ ∑ i ∈ cap ρ x, e x i :=
      Finset.sum_le_sum (fun i hi => le_of_lt (by simpa [cap] using hi))
    have hd : (∑ i ∈ cap ρ x, e x i) ≤ E x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => e_nonneg x i)
    have hce : (((cap ρ x).card : ℝ) * ρ^2) * E x ≤ 1 * E x := by
      simpa [mul_assoc] using (hc.trans hd)
    exact (mul_le_mul_right he).mp hce

-- The transcript is stored in reverse order; query may be an arbitrary history-dependent rule.
def run (query : List (V I) → V I) (oracle : V I → V I) : ℕ → List (V I) → List (V I)
  | 0, h => h
  | n+1, h => run query oracle n (oracle (query h) :: h)

def visited (ρ : ℝ) (query : List (V I) → V I) : ℕ → List (V I) → Finset I
  | 0, _ => ∅
  | n+1, h => cap ρ (query h) ∪ visited ρ query n (query h :: h)

theorem indistinguishable (ρ : ℝ) (query : List (V I) → V I) (i : I)
    (n : ℕ) (history : List (V I)) (hi : i ∉ visited ρ query n history) :
    run query (reply ρ i) n history = run query id n history := by
  induction n generalizing history with
  | zero => rfl
  | succ n ih =>
    simp only [visited, Finset.mem_union, not_or] at hi
    simp only [run, reply, if_neg hi.1, id_eq]
    exact ih _ hi.2

theorem visited_bound (ρ : ℝ) (query : List (V I) → V I) (n : ℕ) (h : List (V I)) :
    ((visited ρ query n h).card : ℝ) * ρ^2 ≤ n := by
  induction n generalizing h with
  | zero => simp [visited]
  | succ n ih =>
    rw [visited, Nat.cast_succ]
    let a := cap ρ (query h)
    let b := visited ρ query n (query h :: h)
    have hcard : ((a ∪ b).card : ℝ) ≤ a.card + b.card := by
      exact_mod_cast Finset.card_union_le a b
    have hh := mul_le_mul_of_nonneg_right hcard (sq_nonneg ρ)
    change ((a ∪ b).card : ℝ) * ρ^2 ≤ (n : ℝ) + 1
    calc
      _ ≤ ((a.card : ℝ) + b.card) * ρ^2 := hh
      _ ≤ _ := by
        rw [add_mul]
        linarith [cap_bound ρ (query h), ih (query h :: h)]

theorem accepted_bound (ρ : ℝ) (query : List (V I) → V I) (judge : List (V I) → Bool)
    (n : ℕ) :
    ((Finset.univ.filter (fun i => judge (run query (reply ρ i) n []) = true) : Finset I).card : ℝ) * ρ^2
    ≤ n + (if judge (run query id n []) then ((Fintype.card I : ℕ) : ℝ) * ρ^2 else 0) := by
  split
  · rename_i hb
    have hh : (((Finset.univ.filter (fun i => judge (run query (reply ρ i) n []) = true) : Finset I).card : ℕ) : ℝ)
            ≤ Fintype.card I := by exact_mod_cast Finset.card_le_univ _
    linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg ρ), show (0 : ℝ) ≤ n by exact Nat.cast_nonneg n]
  · rename_i hb
    have hh : (Finset.univ.filter (fun i => judge (run query (reply ρ i) n []) = true) : Finset I)
      ⊆ visited ρ query n [] := by
      intro i hi
      by_contra hm
      exact hb ((indistinguishable ρ query i n [] hm) ▸ (Finset.mem_filter.mp hi).2)
    have hcard : (((Finset.univ.filter (fun i => judge (run query (reply ρ i) n []) = true) : Finset I).card : ℕ) : ℝ)
            ≤ (visited ρ query n []).card := by exact_mod_cast Finset.card_le_card hh
    rw [add_zero]
    exact (mul_le_mul_of_nonneg_right hcard (sq_nonneg ρ)).trans (visited_bound ρ query n [])

private theorem hcount {J : Type*} [Fintype J] (p : J → Prop) [DecidablePred p] :
      (∑ j, if p j then (1 : ℝ) else 0) = ((Finset.univ.filter p).card : ℝ) := by
  rw [← Finset.sum_filter]; simp

-- The only assumptions on the randomized algorithm are a finite uniform random tape
-- and a worst-case two-thirds success guarantee on every member of this family.
theorem randomized_barrier {T : Type*} [Fintype T] [Nonempty T]
    (ρ : ℝ) (n : ℕ) (query : T → List (V I) → V I) (judge : T → List (V I) → Bool)
    (h0 : 3 * (Finset.univ.filter fun t => judge t (run (query t) id n []) = true).card ≤
      Fintype.card T)
    (h1 : ∀ i : I, 2 * Fintype.card T ≤
       3 * (Finset.univ.filter fun t => judge t (run (query t) (reply ρ i) n []) = true).card) :
    (Fintype.card I : ℝ) * ρ^2 ≤ 3 * n := by
  let f : T → I → ℝ := fun t i => if judge t (run (query t) (reply ρ i) n []) = true then 1 else 0
  let g : T → ℝ := fun t => if judge t (run (query t) id n []) = true then 1 else 0
  have ha (t : T) : (∑ i, f t i) * ρ^2 ≤ n + g t * ((Fintype.card I : ℝ) * ρ^2) := by
    dsimp [f, g]
    rw [hcount (fun i => judge t (run (query t) (reply ρ i) n []) = true)]
    have H := accepted_bound ρ (query t) (judge t) n
    split <;> rename_i h <;> simp_all
  have hg : 3 * (∑ t, g t) ≤ (Fintype.card T : ℝ) := by
    dsimp [g]
    rw [hcount (fun t => judge t (run (query t) id n []) = true)]
    exact_mod_cast h0
  have hf (i : I) : 2 * (Fintype.card T : ℝ) ≤ 3 * (∑ t, f t i) := by
    dsimp [f]
    rw [hcount (fun t => judge t (run (query t) (reply ρ i) n []) = true)]
    exact_mod_cast h1 i
  let M := (Fintype.card I : ℝ)
  let K := (Fintype.card T : ℝ)
  have hMr : 0 ≤ M * ρ^2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hK : 0 < K := by
    change 0 < (Fintype.card T : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card T)
  have hlo : M * (2 * K) ≤ 3 * ∑ t, ∑ i, f t i := by
    have hl := Finset.sum_le_sum (s := (Finset.univ : Finset I)) fun i _ => hf i
    rw [show (∑ i, 3 * ∑ t, f t i) = 3 * ∑ t, ∑ i, f t i by rw [Finset.sum_comm (f := f), Finset.mul_sum]] at hl
    simp at hl
    dsimp [M, K]
    nlinarith only [hl]
  have hhi : (∑ t, ∑ i, f t i) * ρ^2 ≤ K * n + (∑ t, g t) * (M * ρ^2) := by
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset T)) fun t _ => ha t
    simpa only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, K, M] using hh
  apply (mul_le_mul_right hK).mp
  nlinarith only [mul_le_mul_of_nonneg_right hlo (sq_nonneg ρ), hhi,
    mul_le_mul_of_nonneg_right hg hMr]

-- Lower bound for full reconstruction follows even if one checks just the off-diagonal
-- coefficient of each block: any strict uniform error < 1/4 separates 0 from 1/2.
theorem quarter_separates (a : ℝ) :
    (|a| < 1/4 → ¬ (1/4 < a)) ∧ (|a - 1/2| < 1/4 → 1/4 < a) := by
  constructor
  · intro h
    linarith [(abs_lt.mp h).2]
  · intro h
    linarith [(abs_lt.mp h).1]

-- The perturbation is exactly a two-column update, exchanging the coordinates in
-- one pair. In particular it has rank at most two, independent of dimension.
omit [Fintype I] in
theorem two_columns (i : I) (x : V I) (j : I) :
    diff (addLink i x) x j =
      (if j = i then (x i).2/2 else 0, if j = i then (x i).1/2 else 0) := by
  by_cases h : j = i <;> simp [diff, addLink, h]

theorem link_ceiling (x : V I) (i : I) : E (addLink i x) ≤ 9 * E x / 4 := by
  unfold E
  rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  norm_num
  apply Finset.sum_le_sum
  intro j _
  by_cases h : j = i
  · simp [e, addLink, h]
    nlinarith [sq_nonneg ((x i).1 - (x i).2)]
  · simp [e, addLink, h]
    nlinarith [sq_nonneg (x j).1, sq_nonneg (x j).2]

theorem reconstruction_barrier {T : Type*} [Fintype T] [Nonempty T]
    (ρ : ℝ) (n : ℕ) (query : T → List (V I) → V I) (estimate : T → List (V I) → I → ℝ)
    (h0 : 2 * Fintype.card T ≤ 3 * (Finset.univ.filter fun t =>
      ∀ j, |estimate t (run (query t) id n []) j| < 1/4).card)
    (h1 : ∀ i : I, 2 * Fintype.card T ≤ 3 * (Finset.univ.filter fun t =>
      |estimate t (run (query t) (reply ρ i) n []) i - 1/2| < 1/4).card) :
    (Fintype.card I : ℝ) * ρ^2 ≤ 3 * n := by
  let judge : T → List (V I) → Bool := fun t h => decide (∃ j, 1/4 < estimate t h j)
  apply randomized_barrier ρ n query judge
  · have hdis : Disjoint
       (Finset.univ.filter fun t => ∀ j, |estimate t (run (query t) id n []) j| < 1/4)
       (Finset.univ.filter fun t => judge t (run (query t) id n []) = true) := by
      apply Finset.disjoint_left.mpr
      intro t ht hu
      obtain ⟨i, hi⟩ : ∃ j, 1/4 < estimate t (run (query t) id n []) j := by
        simpa [judge] using (Finset.mem_filter.mp hu).2
      exact (quarter_separates _).1 ((Finset.mem_filter.mp ht).2 i) hi
    have hc := Finset.card_le_univ
      ((Finset.univ.filter fun t => ∀ j, |estimate t (run (query t) id n []) j| < 1/4) ∪
       (Finset.univ.filter fun t => judge t (run (query t) id n []) = true))
    rw [Finset.card_union_of_disjoint hdis] at hc
    omega
  · intro i
    refine (h1 i).trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro t ht
    have hi := (quarter_separates _).2 (Finset.mem_filter.mp ht).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, judge, decide_eq_true_eq]
    exact ⟨i,hi⟩

end
end HiddenCoupling
