import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic

namespace BradleyTerryA
open scoped BigOperators

noncomputable def resistance {V : Type*} (E : (V → ℝ) → ℝ) (i j : V) : ℝ :=
  sSup (Set.insert 0 (Set.range fun z : V → ℝ => (z i-z j)^2 / E z))

lemma resistance_lower {V : Type*} {E : (V → ℝ) → ℝ} {i j : V}
    (h : BddAbove (Set.insert 0 (Set.range fun z : V → ℝ => (z i-z j)^2 / E z)))
    (z : V → ℝ) : (z i-z j)^2 / E z ≤ resistance E i j :=
  le_csSup h (Set.mem_insert_of_mem _ (Set.mem_range_self z))

lemma resistance_upper {V : Type*} {E : (V → ℝ) → ℝ} {i j : V} {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ z : V → ℝ, (z i-z j)^2 / E z ≤ b) :
    resistance E i j ≤ b := by
  apply csSup_le ⟨0, Set.mem_insert _ _⟩
  intro x hx
  rcases hx with rfl | ⟨z, rfl⟩
  · exact hb
  · exact h z

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Star energy, indexed by all vertices, with a harmless zero term for the hub. -/
noncomputable def starEnergy (hub : V) (c : V → ℝ) (z : V → ℝ) : ℝ :=
  ∑ i, c i * (z i-z hub)^2

omit [DecidableEq V] in
lemma star_term_le {hub : V} {c : V → ℝ} (hc : ∀ i, 0 ≤ c i) (i : V) (z : V → ℝ) :
    c i * (z i-z hub)^2 ≤ starEnergy hub c z := by
  exact Finset.single_le_sum (f := fun i => c i * (z i-z hub)^2)
    (fun j _ => mul_nonneg (hc j) (sq_nonneg _)) (Finset.mem_univ i)

lemma star_two_terms_le {hub : V} {c : V → ℝ} (hc : ∀ i, 0 ≤ c i)
    {i j : V} (hij : i ≠ j) (z : V → ℝ) :
    c i * (z i-z hub)^2 + c j * (z j-z hub)^2 ≤ starEnergy hub c z := by
  classical
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({i,j} : Finset V))
    (f := fun k => c k * (z k-z hub)^2)
    (fun k _ _ => mul_nonneg (hc k) (sq_nonneg _))
  simpa [hij] using h

lemma star_path (p q a b : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (a-b)^2 ≤ (1/p+1/q)*(p*a^2+q*b^2) := by
  have H : (a-b)^2*(p*q) ≤ (q+p)*(p*a^2+q*b^2) := by
    nlinarith only [sq_nonneg (p*a+q*b)]
  have E : 1/p+1/q = (q+p)/(p*q) := by field_simp
  rw [E, div_mul_eq_mul_div]
  exact (le_div_iff₀ (mul_pos hp hq)).mpr H

noncomputable def leafResistance (hub : V) (c : V → ℝ) (i : V) : ℝ :=
  if i = hub then 0 else 1/c i

lemma star_path_energy {hub : V} {c : V → ℝ} (hc0 : ∀ i, 0 ≤ c i)
    (hc : ∀ i ≠ hub, 0 < c i) (i j : V) (z : V → ℝ) :
    (z i-z j)^2 ≤ (leafResistance hub c i + leafResistance hub c j) * starEnergy hub c z := by
  classical
  have rpos (i : V) : 0 ≤ leafResistance hub c i := by
    unfold leafResistance
    split
    · exact le_rfl
    · exact (div_pos (by norm_num : (0:ℝ)<1) (hc i ‹_›)).le
  by_cases hi : i = hub
  · subst i
    by_cases hj : j = hub
    · subst j; simp [leafResistance]
    · simp only [leafResistance, ↓reduceIte, hj, zero_add]
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (hc j hj)]
      have H := star_term_le (hub := hub) hc0 j z
      nlinarith only [H]
  · by_cases hj : j = hub
    · subst j
      simp only [leafResistance, ↓reduceIte, hi, add_zero]
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (hc i hi)]
      have H := star_term_le (hub := hub) hc0 i z
      nlinarith only [H]
    · by_cases hij : i = j
      · subst j
        simpa only [sub_self, zero_pow (by decide : (2:ℕ) ≠ 0)] using
          mul_nonneg (add_nonneg (rpos i) (rpos i)) (show 0 ≤ starEnergy hub c z by
            exact Finset.sum_nonneg (fun k _ => mul_nonneg (hc0 k) (sq_nonneg _)))
      · simp only [leafResistance, hi, hj, if_false]
        have H := star_path (c i) (c j) (z i-z hub) (z j-z hub) (hc i hi) (hc j hj)
        rw [show z i-z hub-(z j-z hub) = z i-z j by ring] at H
        exact H.trans (mul_le_mul_of_nonneg_left (star_two_terms_le (hub := hub) hc0 hij z)
          (add_nonneg (div_pos zero_lt_one (hc i hi)).le (div_pos zero_lt_one (hc j hj)).le))

lemma resistance_le_star {hub : V} {c : V → ℝ} {E : (V → ℝ) → ℝ}
    (hc0 : ∀ i, 0 ≤ c i) (hc : ∀ i ≠ hub, 0 < c i) (hE : ∀ z, starEnergy hub c z ≤ E z)
    (i j : V) :
    resistance E i j ≤ leafResistance hub c i + leafResistance hub c j := by
  classical
  have rpos (i : V) : 0 ≤ leafResistance hub c i := by
    unfold leafResistance
    split
    · exact le_rfl
    · exact (div_pos (by norm_num : (0:ℝ)<1) (hc i ‹_›)).le
  have hb := add_nonneg (rpos i) (rpos j)
  apply resistance_upper hb
  intro z
  have h0 : 0 ≤ E z :=
    (Finset.sum_nonneg (fun k _ => mul_nonneg (hc0 k) (sq_nonneg _))).trans (hE z)
  rcases h0.eq_or_lt with h | h
  · simpa [← h] using hb
  · exact (div_le_iff₀ h).mpr ((star_path_energy hc0 hc i j z).trans (mul_le_mul_of_nonneg_left (hE z) hb))

lemma resistance_star_bdd {hub : V} {c : V → ℝ} {E : (V → ℝ) → ℝ}
    (hc0 : ∀ i, 0 ≤ c i) (hc : ∀ i ≠ hub, 0 < c i) (hE : ∀ z, starEnergy hub c z ≤ E z)
    (i j : V) :
    BddAbove (Set.insert 0 (Set.range fun z : V → ℝ => (z i-z j)^2 / E z)) := by
  classical
  have rpos (i : V) : 0 ≤ leafResistance hub c i := by
    unfold leafResistance
    split
    · exact le_rfl
    · exact (div_pos (by norm_num : (0:ℝ)<1) (hc i ‹_›)).le
  have hb := add_nonneg (rpos i) (rpos j)
  refine ⟨leafResistance hub c i + leafResistance hub c j, fun x hx => ?_⟩
  rcases hx with rfl | ⟨z, rfl⟩
  · exact hb
  · have h0 : 0 ≤ E z :=
      (Finset.sum_nonneg (fun k _ => mul_nonneg (hc0 k) (sq_nonneg _))).trans (hE z)
    rcases h0.eq_or_lt with h | h
    · simpa [← h] using hb
    · exact (div_le_iff₀ h).mpr ((star_path_energy hc0 hc i j z).trans (mul_le_mul_of_nonneg_left (hE z) hb))


lemma resistance_symm {α : Type*} (E : (α → ℝ) → ℝ) (i j : α) :
    resistance E i j = resistance E j i := by
  unfold resistance
  have H (z : α → ℝ) : (z i-z j)^2 = (z j-z i)^2 := by ring
  simp only [H]

lemma resistance_nonneg {α : Type*} {E : (α → ℝ) → ℝ} {i j : α}
    (h : BddAbove (Set.insert 0 (Set.range fun z : α → ℝ => (z i-z j)^2 / E z))) :
    0 ≤ resistance E i j := le_csSup h (Set.mem_insert _ _)

noncomputable def cutPotential (i : Option V) : ℝ := if i.isNone then 1 else 0

/-- Full information energy with exceptional vertex `none` and stable vertices `some i`. -/
noncomputable def fullEnergy (g : V → V → ℝ) (c : V → ℝ) (z : Option V → ℝ) : ℝ :=
  (∑ i, ∑ j, g i j * (z (some i) - z (some j))^2) / 2 +
  ∑ i, c i * (z (some i) - z none)^2

omit [DecidableEq V] in
lemma fullEnergy_cut (g : V → V → ℝ) (c : V → ℝ) :
    fullEnergy g c cutPotential = ∑ i, c i := by
  simp [fullEnergy, cutPotential]
  
omit [DecidableEq V] in
lemma fullEnergy_dominates {g : V → V → ℝ} {c : V → ℝ} (hg : ∀ i j, 0 ≤ g i j)
    (z : Option V → ℝ) :
    starEnergy none (fun k => k.elim 0 c) z ≤ fullEnergy g c z := by
  rw [starEnergy, Fintype.sum_option]
  simp only [Option.elim_none, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero,
    zero_add, Option.elim_some, fullEnergy]
  apply le_add_of_nonneg_left
  apply div_nonneg _ (by norm_num)
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_nonneg (hg i j) (sq_nonneg _)))

lemma full_cut_lower {g : V → V → ℝ} {c : V → ℝ} (hg : ∀ i j, 0 ≤ g i j)
    (hc : ∀ i, 0 < c i) (i : V) :
    1/(∑ j, c j) ≤ resistance (fullEnergy g c) (some i) none := by
  classical
  have H := resistance_star_bdd (hub := (none : Option V)) (c := fun k => k.elim 0 c)
    (fun k => by cases k with | none => exact le_rfl | some k => exact (hc k).le)
    (fun k hk => by cases k with | none => contradiction | some k => exact hc k)
    (fullEnergy_dominates hg) (some i) none
  simpa [fullEnergy_cut, cutPotential] using resistance_lower H cutPotential

noncomputable def pairRisk {α : Type*} [Fintype α] (E : (α → ℝ) → ℝ) : ℝ :=
  (∑ i, ∑ j, resistance E i j) / (2 * Fintype.card α)

lemma pairRisk_le_star {hub : V} {c : V → ℝ} {E : (V → ℝ) → ℝ}
    (hc0 : ∀ i, 0 ≤ c i) (hc : ∀ i ≠ hub, 0 < c i) (hE : ∀ z, starEnergy hub c z ≤ E z) :
    pairRisk E ≤ ∑ i, leafResistance hub c i := by
  by_cases hcard : Fintype.card V = 0
  · haveI : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    exact isEmptyElim hub
  have hc' : (0:ℝ) < 2 * Fintype.card V := by
    have H := Nat.pos_of_ne_zero hcard
    positivity
  unfold pairRisk
  apply (div_le_iff₀ hc').mpr
  calc
    _ ≤ ∑ i, ∑ j, (leafResistance hub c i + leafResistance hub c j) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => resistance_le_star hc0 hc hE i j))
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring

lemma pairRisk_cut_lower {g : V → V → ℝ} {c : V → ℝ} (hg : ∀ i j, 0 ≤ g i j)
    (hc : ∀ i, 0 < c i) :
    (Fintype.card V : ℝ)/(Fintype.card V+1) * (1/(∑ j, c j)) ≤ pairRisk (fullEnergy g c) := by
  classical
  let E := fullEnergy g c
  have rnonneg (i j : Option V) : 0 ≤ resistance E i j := by
    apply resistance_nonneg
    exact resistance_star_bdd (hub := (none : Option V)) (c := fun k => k.elim 0 c)
      (fun k => by cases k with | none => exact le_rfl | some k => exact (hc k).le)
      (fun k hk => by cases k with | none => contradiction | some k => exact hc k)
      (fullEnergy_dominates hg) i j
  have L : (Fintype.card V : ℝ) * (1/(∑ j, c j)) ≤ ∑ i, resistance E (some i) none := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun i _ => full_cut_lower hg hc i)
  have M : (∑ i : Option V, ∑ j : Option V, resistance E i j) ≥
      2 * ((Fintype.card V : ℝ) * (1/(∑ j, c j))) := by
    simp only [Fintype.sum_option, Finset.sum_add_distrib]
    have H : 0 ≤ ∑ i : V, ∑ j : V, resistance E (some i) (some j) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => rnonneg _ _
    have H' : (∑ i : V, resistance E none (some i)) = ∑ i : V, resistance E (some i) none := by
      exact Finset.sum_congr rfl fun i _ => resistance_symm E _ _
    rw [H']
    linarith [rnonneg none none]
  change _ ≤ (∑ i : Option V, ∑ j : Option V, resistance E i j) / (2 * Fintype.card (Option V))
  rw [Fintype.card_option, Nat.cast_add, Nat.cast_one]
  have hD : (0:ℝ) < (Fintype.card V : ℝ) + 1 := by positivity
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = 2 * ((Fintype.card V : ℝ) * (1/(∑ j, c j))) := by
      rw [show ((Fintype.card V : ℝ)/(Fintype.card V+1) * (1/(∑ j, c j))) *
          (2*((Fintype.card V : ℝ)+1)) =
          ((Fintype.card V : ℝ)/(Fintype.card V+1)*((Fintype.card V : ℝ)+1)) *
            (2*(1/(∑ j, c j))) by ring, div_mul_cancel₀ _ hD.ne']
      ring
    _ ≤ _ := M

#print axioms pairRisk_le_star
#print axioms pairRisk_cut_lower


lemma reciprocal_tangent (x K : ℝ) (hx : 0 < x) (hK : 0 < K) :
    2 / K - x / K^2 ≤ 1 / x := by
  have P : 0 < K^2*x := by positivity
  apply (le_of_mul_le_mul_right ?_ P)
  have A : (2/K-x/K^2)*(K^2*x) = 2*K*x-x^2 := by field_simp; ring
  have B : 1/x*(K^2*x) = K^2 := by field_simp
  rw [A, B]
  nlinarith [sq_nonneg (x-K)]

lemma growth_bound (s : ℝ) :
    s^8 ≤ 4096 * Real.exp (s^2/2) := by
  have H : s^2/8 ≤ Real.exp (s^2/8) := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have H' : (s^2/8)^4 ≤ (Real.exp (s^2/8))^4 := pow_le_pow_left₀ (by positivity) H 4
  rw [← Real.exp_nat_mul] at H'
  have Z : (4:ℝ)*(s^2/8) = s^2/2 := by ring
  norm_num at H'
  rw [Z] at H'
  nlinarith only [H']

lemma abstract_ratio (n A B L U : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hL : (1/A) * ((n^2+n^4)/(n^2+1)) * Real.exp (n^2/2) ≤ L)
    (hU : U ≤ B * (Real.exp (n^2/2) + n^8)) :
    n^2/(4097*A*B) * U ≤ L := by
  have hD : (0:ℝ) < 4097*A*B := by positivity
  have hF : (n^2+n^4)/(n^2+1) = n^2 := by
    field_simp
    ring
  rw [hF] at hL
  have hcoef : 0 ≤ n^2/(4097*A*B) := by positivity
  have hU' : U ≤ B * (4097 * Real.exp (n^2/2)) := by
    apply hU.trans
    have hh := growth_bound n
    apply mul_le_mul_of_nonneg_left _ hB.le
    linarith
  calc
    _ ≤ n^2/(4097*A*B) * (B * (4097 * Real.exp (n^2/2))) := mul_le_mul_of_nonneg_left hU' hcoef
    _ = (1/A)*n^2*Real.exp (n^2/2) := by field_simp; ring
    _ ≤ _ := hL

#print axioms abstract_ratio

end BradleyTerryA
