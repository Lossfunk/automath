import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace BipartiteContracts

structure Model (n : ℕ) where
  left : Fin n → ℚ
  right : Fin n → ℚ
  edge : Fin n → Fin n → ℚ
  costL : Fin n → ℚ
  costR : Fin n → ℚ

namespace Model

abbrev Choice (n : ℕ) := (Fin n → Bool) × (Fin n → Bool)

def bit : Bool → ℚ
  | false => 0
  | true => 1

theorem bit_le_one (x : Bool) : bit x ≤ 1 := by cases x <;> decide
theorem bit_nonneg (x : Bool) : 0 ≤ bit x := by cases x <;> decide

def reward (m : Model n) (x : Choice n) : ℚ :=
  (∑ i, m.left i * bit (x.1 i)) + (∑ j, m.right j * bit (x.2 j)) +
    ∑ i, ∑ j, m.edge i j * bit (x.1 i || x.2 j)

def expense (m : Model n) (x : Choice n) : ℚ :=
  (∑ i, m.costL i * bit (x.1 i)) + ∑ j, m.costR j * bit (x.2 j)

def utility (m : Model n) (t : ℚ) (x : Choice n) : ℚ := reward m x - t * expense m x

def mass (m : Model n) : ℚ := (∑ i, m.costL i) + ∑ j, m.costR j

structure Valid (m : Model n) : Prop where
  left : ∀ i, 0 ≤ m.left i
  right : ∀ i, 0 ≤ m.right i
  edge : ∀ i j, 0 ≤ m.edge i j
  costL : ∀ i, 0 ≤ m.costL i
  costR : ∀ j, 0 ≤ m.costR j

theorem mass_nonneg (m : Model n) (hv : m.Valid) : 0 ≤ m.mass :=
  add_nonneg (Finset.sum_nonneg (fun i _ => hv.costL i)) (Finset.sum_nonneg (fun j _ => hv.costR j))

def strictWinner (m : Model n) (t : ℚ) (x : Choice n) :=
  ∀ y : Choice n, y ≠ x → utility m t y < utility m t x

def extendChoice (a b : Bool) (x : Choice n) : Choice (n+1) :=
  (Fin.cons a x.1, Fin.cons b x.2)

def oldChoice (y : Choice (n+1)) : Choice n := (fun i => y.1 i.succ, fun i => y.2 i.succ)

theorem choice_eta (y : Choice (n+1)) :
    extendChoice (y.1 0) (y.2 0) (oldChoice y) = y := by
  apply Prod.ext
  · funext j
    exact Fin.cases (by simp [extendChoice]) (fun i => by simp [extendChoice,oldChoice]) j
  · funext j
    exact Fin.cases (by simp [extendChoice]) (fun i => by simp [extendChoice,oldChoice]) j

@[simp] theorem old_extend (a b : Bool) (x : Choice n) :
    oldChoice (extendChoice a b x) = x := by
  apply Prod.ext <;> funext i <;> simp [oldChoice,extendChoice]

def gateCost (m : Model n) := 12 * m.mass + 6

def step (m : Model n) : Model (n+1) where
  left := Fin.cons (5*m.gateCost/2) (fun i => m.left i + 4*m.costL i)
  right := Fin.cons (5*m.gateCost/2) (fun j => m.right j + 4*m.costR j)
  costL := Fin.cons m.gateCost (fun i => 3*m.costL i)
  costR := Fin.cons m.gateCost (fun j => 3*m.costR j)
  edge := Fin.cons
    (Fin.cons 0 (fun j => 2*m.costR j))
    (fun i => Fin.cons (2*m.costL i) (m.edge i))

theorem gate_nonneg (m : Model n) (hv : m.Valid) : 0 ≤ m.gateCost := by
  have := mass_nonneg m hv
  unfold gateCost
  linarith

theorem step_valid (m : Model n) (hv : m.Valid) : m.step.Valid := by
  have hc := gate_nonneg m hv
  constructor
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [step]; linarith [hc]
    · simp [step]; have := hv.left i; have := hv.costL i; linarith
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [step]; linarith [hc]
    · simp [step]; have := hv.right i; have := hv.costR i; linarith
  · intro i j
    refine Fin.cases (Fin.cases ?_ (fun j => ?_) j)
      (fun i => Fin.cases ?_ (fun j => ?_) j) i
    · simp [step]
    · simp [step]; have := hv.costR j; linarith
    · simp [step]; have := hv.costL i; linarith
    · simpa [step] using hv.edge i j
  · intro i
    exact Fin.cases (by simpa [step] using hc) (fun i => by
      simp [step]; have := hv.costL i; linarith) i
  · intro j
    exact Fin.cases (by simpa [step] using hc) (fun j => by
      simp [step]; have := hv.costR j; linarith) j

def incidentL (m : Model n) (b : Bool) (x : Choice n) : ℚ :=
  ∑ i, (2*m.costL i) * bit (x.1 i || b)

def incidentR (m : Model n) (a : Bool) (x : Choice n) : ℚ :=
  ∑ j, (2*m.costR j) * bit (a || x.2 j)

/-- Expansion of the actual weighted bipartite coverage objective by the two new actions. -/
theorem step_utility (m : Model n) (t : ℚ) (a b : Bool) (x : Choice n) :
    utility m.step t (extendChoice a b x) =
      utility m (3*t-4) x + (5/2-t)*m.gateCost*(bit a + bit b) +
      incidentL m b x + incidentR m a x := by
  simp only [utility,reward,expense,step,extendChoice,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
    incidentL,incidentR,zero_mul,zero_add,Finset.sum_add_distrib,add_mul,mul_assoc,← Finset.mul_sum]
  ring

end Model
end BipartiteContracts
