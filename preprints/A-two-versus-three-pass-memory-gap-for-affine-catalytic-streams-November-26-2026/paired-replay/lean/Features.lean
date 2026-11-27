import PairedReplay
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fin.VecNotation

namespace Catalytic
open scoped BigOperators
variable {F A : Type*} [Field F]

abbrev PairSymbol (h : ℕ) := Fin h × Fin 2

def splitA {h : ℕ} (i : F) (v : A → PairSymbol h → F) (x : A) (q : Fin h) : F :=
  v x (q,0)+i*v x (q,1)

def splitB {h : ℕ} (i : F) (v : A → PairSymbol h → F) (x : A) (q : Fin h) : F :=
  (v x (q,0)-i*v x (q,1))/2

theorem hyper_dot {h : ℕ} (i : F) (hi : i^2 = -1) (h₂ : (2:F) ≠ 0)
    (v : A → PairSymbol h → F) (x y : A) :
    hyperKernel (splitA i v) (splitB i v) x y =
      ∑ q : PairSymbol h, v x q*v y q := by
  rw [Fintype.sum_prod_type]
  unfold hyperKernel
  apply Finset.sum_congr rfl
  intro q _
  simp only [Fin.sum_univ_two, splitA, splitB]
  field_simp
  linear_combination (-2*(v x (q,1))*(v y (q,1))) * hi

def oneHot {I : Type*} [DecidableEq I] (x y : I) : F := if x=y then 1 else 0

theorem oneHot_dot {I : Type*} [Fintype I] [DecidableEq I] (x y : I) :
    (∑ j, oneHot (F := F) x j * oneHot y j) = oneHot x y := by
  rw [Finset.sum_eq_single x]
  · simp [oneHot,eq_comm]
  · intro j _ hj
    simp [oneHot,Ne.symm hj]
  · simp

theorem oneHot_sparse {h : ℕ} (i : F) (x : PairSymbol h) (q : Fin h) (hq : q ≠ x.1) :
    splitA i (oneHot (F := F)) x q=0 ∧ splitB i oneHot x q=0 := by
  have h0 : x≠(q,0) := fun e => hq (congrArg Prod.fst e).symm
  have h1 : x≠(q,1) := fun e => hq (congrArg Prod.fst e).symm
  simp [splitA,splitB,oneHot,h0,h1]

theorem oneHot_pair_exact {h p : ℕ} (i : F) (hi : i^2 = -1) (h₂ : (2:F) ≠ 0)
    (dirty : Fin (h*p) → F) (x : Fin (2*p) → PairSymbol h) :
    (2*p : ℕ) + 2 * immediateReplay (splitA i oneHot) (splitB i oneHot) dirty x =
      squareFrequency x := by
  rw [immediate_exact, squareFrequency_pairs, Fintype.card_fin]
  congr 1
  congr 1
  unfold orderedPairs
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  by_cases hst : s<t
  · simp only [hst, if_true]
    rw [hyper_dot i hi h₂, oneHot_dot]
    rfl
  · simp [hst]

#print axioms hyper_dot
#print axioms oneHot_pair_exact
end Catalytic
