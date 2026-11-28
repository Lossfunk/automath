import BiasBound

noncomputable section
open scoped BigOperators
namespace PairedDiscordance

variable {T Y : Type*}

def batchTree (i : T) : ℕ → (ℝ → PairTree T Y) → PairTree T Y
  | 0, after => after 0
  | n+1, after => .sample i fun o => batchTree i n (fun z => after (signed o+z))

def twoBatchTree (i : T) : ℕ → (ℝ → ℝ → PairTree T Y) → PairTree T Y
  | 0, after => after 0 0
  | n+1, after => .sample i fun a => .sample i fun b =>
      twoBatchTree i n (fun x y => after (signed a+x) (signed b+y))

def walk2 (P : OutcomeLaw T) (i : T) : ℕ → (ℝ → ℝ → ℝ) → ℝ
  | 0, f => f 0 0
  | n+1, f => ∑ a, ∑ b, P.mass i a*P.mass i b*walk2 P i n (fun x y => f (signed a+x) (signed b+y))

theorem batch_law (P : OutcomeLaw T) (i : T) (n : ℕ)
    (after : ℝ → PairTree T Y) (F : Y → ℝ) :
    (batchTree i n after).expect P F = walk (P.mass i) signed n (fun x => (after x).expect P F) := by
  induction n generalizing after with
  | zero => rfl
  | succ n ih => simp only [batchTree,PairTree.expect,walk,ih]

theorem twoBatch_law (P : OutcomeLaw T) (i : T) (n : ℕ)
    (after : ℝ → ℝ → PairTree T Y) (F : Y → ℝ) :
    (twoBatchTree i n after).expect P F = walk2 P i n (fun x y => (after x y).expect P F) := by
  induction n generalizing after with
  | zero => rfl
  | succ n ih =>
    simp only [twoBatchTree,PairTree.expect,walk2,ih,Finset.mul_sum,mul_assoc]

theorem walk2_left (P : OutcomeLaw T) (i : T) (n : ℕ) (f : ℝ → ℝ) :
    walk2 P i n (fun x _ => f x) = walk (P.mass i) signed n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [walk2,walk,ih]
    apply Finset.sum_congr rfl
    intro a _
    let V := walk (P.mass i) signed n (fun z => f (signed a+z))
    calc
      _ = ∑ b, (P.mass i a*V)*P.mass i b := by
        apply Finset.sum_congr rfl
        intro b _
        dsimp [V]
        ring
      _ = _ := by rw [← Finset.mul_sum,P.total i,mul_one]

theorem walk2_right (P : OutcomeLaw T) (i : T) (n : ℕ) (f : ℝ → ℝ) :
    walk2 P i n (fun _ y => f y) = walk (P.mass i) signed n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [walk2,walk,ih,mul_assoc,← Finset.mul_sum,← Finset.sum_mul,P.total,one_mul]

theorem walk2_sum (P : OutcomeLaw T) (i : T) (n : ℕ) (f : ℝ → ℝ) :
    walk2 P i n (fun x y => f (x+y)) = walk (P.mass i) signed (2*n) f := by
  induction n generalizing f with
  | zero => simp [walk2,walk]
  | succ n ih =>
    have h : 2*(n+1) = (2*n+1)+1 := by omega
    rw [show 2*n.succ=(2*n+1)+1 from h]
    simp only [walk2,walk,Finset.mul_sum,mul_assoc]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    have h₁ : (fun x y : ℝ => f (signed a+x+(signed b+y))) =
        (fun x y : ℝ => (fun z => f (signed a+(signed b+z))) (x+y)) := by
      funext x y; congr 1; ring
    rw [h₁,ih (fun z => f (signed a+(signed b+z)))]

theorem walk2_diff (P : OutcomeLaw T) (i : T) (n : ℕ) (f : ℝ → ℝ) :
    walk2 P i n (fun x y => f (x-y)) = walk (pairMass P i) diffVal n f := by
  induction n generalizing f with
  | zero => simp [walk2,walk]
  | succ n ih =>
    simp only [walk2,walk,Fintype.sum_prod_type,pairMass,diffVal]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    have h₁ : (fun x y : ℝ => f (signed a+x-(signed b+y))) =
        (fun x y : ℝ => (fun z => f (signed a-signed b+z)) (x-y)) := by
      funext x y; congr 1; ring
    rw [h₁,ih (fun z => f (signed a-signed b+z))]

theorem walk2_le (P : OutcomeLaw T) (i : T) (n : ℕ) (f g : ℝ → ℝ → ℝ)
    (h : ∀ x y, f x y ≤ g x y) : walk2 P i n f ≤ walk2 P i n g := by
  induction n generalizing f g with
  | zero => exact h 0 0
  | succ n ih =>
    apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro b _
    exact mul_le_mul_of_nonneg_left (ih _ _ (fun x y => h _ _))
      (mul_nonneg (P.nonneg i a) (P.nonneg i b))

theorem walk2_add (P : OutcomeLaw T) (i : T) (n : ℕ) (f g : ℝ → ℝ → ℝ) :
    walk2 P i n (fun x y => f x y+g x y) = walk2 P i n f+walk2 P i n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [walk2,ih,mul_add,Finset.sum_add_distrib]

theorem walk2_smul (P : OutcomeLaw T) (i : T) (n : ℕ) (c : ℝ) (f : ℝ → ℝ → ℝ) :
    walk2 P i n (fun x y => c*f x y) = c*walk2 P i n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [walk2,ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring

end PairedDiscordance
#print axioms PairedDiscordance.walk2_sum
#print axioms PairedDiscordance.walk2_diff
