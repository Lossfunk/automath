import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open scoped BigOperators
namespace PairedDiscordance
variable {A : Type*} [Fintype A]

def walk (p x : A → ℝ) : ℕ → (ℝ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => ∑ o, p o*walk p x n (fun z => f (x o+z))

theorem walk_const (p x : A → ℝ) (hp : (∑ o,p o)=1) (n : ℕ) (b : ℝ) :
    walk p x n (fun _ => b) = b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [walk,ih,← Finset.sum_mul,hp,one_mul]

theorem walk_add (p x : A → ℝ) (n : ℕ) (f g : ℝ → ℝ) :
    walk p x n (fun z => f z+g z) = walk p x n f+walk p x n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [walk,ih,mul_add,Finset.sum_add_distrib]

theorem walk_smul (p x : A → ℝ) (n : ℕ) (b : ℝ) (f : ℝ → ℝ) :
    walk p x n (fun z => b*f z) = b*walk p x n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [walk,ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring

theorem walk_le (p x : A → ℝ) (hn : ∀ o, 0 ≤ p o) (n : ℕ)
    (f g : ℝ → ℝ) (h : ∀ z, f z ≤ g z) :
    walk p x n f ≤ walk p x n g := by
  induction n generalizing f g with
  | zero => exact h 0
  | succ n ih =>
    apply Finset.sum_le_sum
    intro o _
    exact mul_le_mul_of_nonneg_left (ih _ _ (fun z => h _)) (hn o)

theorem walk_mean (p x : A → ℝ) (hp : (∑ o,p o)=1) (μ : ℝ) (hμ : (∑ o,p o*x o)=μ) (n : ℕ) :
    walk p x n (fun z => z) = n*μ := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    change (∑ o, p o*walk p x n (fun z => x o+z)) = _
    simp only [walk_add p x n (fun _ => x _) (fun z => z),walk_const p x hp,ih,
      mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hp,one_mul,hμ,Nat.cast_succ]
    ring

theorem walk_second (p x : A → ℝ) (hp : (∑ o,p o)=1)
    (hμ : (∑ o,p o*x o)=0) (v : ℝ) (hv : (∑ o,p o*(x o)^2)=v) (n : ℕ) :
    walk p x n (fun z => z^2) = n*v := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    change (∑ o, p o*walk p x n (fun z => (x o+z)^2)) = _
    have hterm (a : ℝ) : walk p x n (fun z => (a+z)^2) = a^2+(n:ℝ)*v := by
      rw [show (fun z : ℝ => (a+z)^2)=(fun z => (a^2+(2*a)*z)+z^2) by funext z;ring]
      rw [walk_add p x n (fun z => a^2+(2*a)*z) (fun z => z^2),
        walk_add p x n (fun _ => a^2) (fun z => (2*a)*z),walk_smul,walk_const p x hp,
        walk_mean p x hp 0 hμ,ih]
      ring
    simp only [hterm,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hp,one_mul,hv,Nat.cast_succ]
    ring

theorem walk_fourth (p x : A → ℝ) (hp : (∑ o,p o)=1)
    (hμ : (∑ o,p o*x o)=0) (v z₄ : ℝ)
    (hv : (∑ o,p o*(x o)^2)=v) (hz : (∑ o,p o*(x o)^4)=z₄) (n : ℕ) :
    walk p x n (fun z => z^4) = n*z₄+3*(n:ℝ)*((n:ℝ)-1)*v^2 := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    change (∑ o, p o*walk p x n (fun z => (x o+z)^4)) = _
    let C := walk p x n (fun z => z^3)
    have hterm (a : ℝ) :
        walk p x n (fun z => (a+z)^4) =
          a^4 + (6*a^2)*((n:ℝ)*v)+(4*a)*C+
            ((n:ℝ)*z₄+3*(n:ℝ)*((n:ℝ)-1)*v^2) := by
      rw [show (fun z : ℝ => (a+z)^4) =
        (fun z => (((a^4+(4*a^3)*z)+(6*a^2)*z^2)+(4*a)*z^3)+z^4) by funext z;ring]
      rw [walk_add p x n _ (fun z => z^4),
        walk_add p x n _ (fun z => (4*a)*z^3),
        walk_add p x n _ (fun z => (6*a^2)*z^2),
        walk_add p x n (fun _ => a^4) (fun z => (4*a^3)*z),
        walk_const p x hp,walk_smul,walk_smul,walk_smul,walk_mean p x hp 0 hμ,
        walk_second p x hp hμ v hv,ih]
      simp [C]
    simp only [hterm,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hp,one_mul,hz,Nat.cast_succ]
    have hf : (∑ o, p o*(6*(x o)^2*((n:ℝ)*v))) = 6*((n:ℝ)*v)*v := by
      calc
        _ = (6*((n:ℝ)*v))*(∑ o,p o*(x o)^2) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro o _
          ring
        _ = _ := by rw [hv]
    have hg : (∑ o, p o*(4*x o*C)) = 0 := by
      calc
        _ = (4*C)*(∑ o,p o*x o) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro o _
          ring
        _ = 0 := by rw [hμ,mul_zero]
    rw [hf,hg]
    ring

end PairedDiscordance
#print axioms PairedDiscordance.walk_fourth
