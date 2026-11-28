import DecisionTree
import CouplingAudit
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
open scoped BigOperators
namespace Leaderboard.QueryTree
variable {Q R S : Type*}

def leaves : QueryTree Q S → List (List (Q × Bool) × S)
  | .leaf s => [([],s)]
  | .ask q no yes =>
    ((leaves no).map fun z => ((q,false) :: z.1,z.2)) ++
    ((leaves yes).map fun z => ((q,true) :: z.1,z.2))

def satisfies (ans : Q → Bool) (p : List (Q × Bool)) : Prop :=
  ∀ z ∈ p, ans z.1 = z.2

theorem satisfies_cons (ans : Q → Bool) (z : Q × Bool) (p : List (Q × Bool)) :
    satisfies ans (z :: p) ↔ ans z.1 = z.2 ∧ satisfies ans p := by
  simp only [satisfies, List.mem_cons, forall_eq_or_imp]

theorem leaves_recode (t : QueryTree Q S) (f : List (Q × Bool) → Q → R) (pre : List (Q × Bool)) :
    leaves (recode f pre t) = (leaves t).map (fun z => (recodePath f pre z.1,z.2)) := by
  induction t generalizing pre with
  | leaf s => rfl
  | ask q no yes ih₀ ih₁ =>
      simp [leaves, recode, ih₀, ih₁, recodePath, List.map_map, Function.comp_def]

theorem leaves_partitions (t : QueryTree Q S) (ans : Q → Bool) (payoff : S → ℝ) :
    (open Classical in ((leaves t).map (fun z => if satisfies ans z.1 then payoff z.2 else 0)).sum) =
      payoff (run ans t) := by
  classical
  induction t with
  | leaf s => simp [leaves, satisfies, run]
  | ask q no yes ih₀ ih₁ =>
      cases ha : ans q
      · simp [leaves, run, List.map_map, Function.comp_def, satisfies_cons, ha, ih₀]
      · simp [leaves, run, List.map_map, Function.comp_def, satisfies_cons, ha, ih₁]

theorem finset_sum_list_swap {Ω T : Type*} [Fintype Ω]
    (xs : List T) (f : Ω → T → ℝ) :
    (∑ x : Ω, (xs.map (f x)).sum) = (xs.map (fun a => ∑ x, f x a)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [Finset.sum_add_distrib, ih]

theorem list_mul_sum {T : Type*} (xs : List T) (f : T → ℝ) (c : ℝ) :
    c * (xs.map f).sum = (xs.map (fun a => c * f a)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [mul_add, ih]

theorem expectation_paths {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (ans : Ω → Q → Bool) (t : QueryTree Q S) (payoff : S → ℝ) :
    (∑ x, w x * payoff (run (ans x) t)) =
      ((leaves t).map (fun z => eventMass w (fun x => satisfies (ans x) z.1) * payoff z.2)).sum := by
  classical
  simp_rw [← leaves_partitions t _ payoff]
  simp only [list_mul_sum]
  rw [finset_sum_list_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  unfold eventMass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : satisfies (ans x) z.1 <;> simp [h]

/-- Compare an adaptive execution with a recoded one by transporting each
fixed leaf event. The transport itself is allowed to depend on the leaf. -/
theorem recode_expectation_eq {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (t : QueryTree Q S)
    (f : List (Q × Bool) → Q → R) (a : Ω → Q → Bool) (b : Ω → R → Bool)
    (h : ∀ z ∈ leaves t, eventMass w (fun x => satisfies (a x) z.1) =
        eventMass w (fun x => satisfies (b x) (recodePath f [] z.1))) (payoff : S → ℝ) :
    (∑ x, w x * payoff (run (a x) t)) = ∑ x, w x * payoff (run (b x) (recode f [] t)) := by
  rw [expectation_paths w a t payoff, expectation_paths w b (recode f [] t) payoff,
    leaves_recode, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  simpa only [Function.comp_apply] using congrArg (fun r => r * payoff z.2) (h z hz)

end Leaderboard.QueryTree

#print axioms Leaderboard.QueryTree.recode_expectation_eq
