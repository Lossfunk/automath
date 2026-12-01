import OneLevel

noncomputable section
open scoped BigOperators
namespace PairedDiscordance
namespace PairTree

variable {T Y Z : Type*}

def atDepth (p : OutcomeLaw T) : PairTree T Y → (ℕ → Y → ℝ) → ℝ
  | .stop y, f => f 0 y
  | .sample i t, f => ∑ o, p.mass i o * (t o).atDepth p (fun n y => f (n+1) y)

def cut : PairTree T Y → ℕ → PairTree T (Option Y)
  | .stop y, _ => .stop (some y)
  | .sample _ _, 0 => .stop none
  | .sample i t, b+1 => .sample i (fun o => (t o).cut b)

theorem cut_capped (t : PairTree T Y) (b : ℕ) : (t.cut b).Capped b := by
  induction t generalizing b with
  | stop y => trivial
  | sample i t ih =>
    cases b with
    | zero => trivial
    | succ b => exact ⟨Nat.succ_pos _,fun o => ih o b⟩

theorem atDepth_const (p : OutcomeLaw T) (t : PairTree T Y) (c : ℝ) :
    t.atDepth p (fun _ _ => c) = c := by
  induction t with
  | stop y => rfl
  | sample i t ih => simp only [atDepth,ih,← Finset.sum_mul,p.total,one_mul]

theorem cut_identity (p : OutcomeLaw T) (t : PairTree T Y) (b : ℕ)
    (f : Y → ℝ) (abort : ℝ) :
    (t.cut b).expect p (fun y => y.elim abort f) =
      t.atDepth p (fun n y => if n ≤ b then f y else abort) := by
  induction t generalizing b with
  | stop y => simp [cut,expect,atDepth]
  | sample i t ih =>
    cases b with
    | zero =>
      simp only [cut,expect,Option.elim,atDepth,Nat.not_succ_le_zero,ite_false]
      simp only [Nat.not_le_of_lt (Nat.succ_pos _),ite_false,atDepth_const,← Finset.sum_mul,p.total,one_mul]
    | succ b =>
      simp only [cut,expect,atDepth,ih,Nat.succ_le_succ_iff]

theorem atDepth_mono (p : OutcomeLaw T) (t : PairTree T Y)
    (f g : ℕ → Y → ℝ) (h : ∀ n y, f n y ≤ g n y) :
    t.atDepth p f ≤ t.atDepth p g := by
  induction t generalizing f g with
  | stop y => exact h 0 y
  | sample i t ih =>
    exact Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left
      (ih o _ _ (fun n y => h (n+1) y)) (p.nonneg i o)

theorem atDepth_ignore (p : OutcomeLaw T) (t : PairTree T Y) (f : Y → ℝ) :
    t.atDepth p (fun _ y => f y) = t.expect p f := by
  induction t with
  | stop y => rfl
  | sample i t ih => simp only [atDepth,expect,ih]

theorem atDepth_add (p : OutcomeLaw T) (t : PairTree T Y) (f g : ℕ → Y → ℝ) :
    t.atDepth p (fun n y => f n y + g n y) = t.atDepth p f + t.atDepth p g := by
  induction t generalizing f g with
  | stop y => rfl
  | sample i t ih => simp only [atDepth,ih,mul_add,Finset.sum_add_distrib]

theorem atDepth_mul (p : OutcomeLaw T) (t : PairTree T Y) (c : ℝ) (f : ℕ → Y → ℝ) :
    t.atDepth p (fun n y => c * f n y) = c * t.atDepth p f := by
  induction t generalizing f with
  | stop y => rfl
  | sample i t ih =>
    simp only [atDepth,ih,Finset.mul_sum]
    exact Finset.sum_congr rfl fun o _ => by ring

def bind (t : PairTree T Y) (k : Y → PairTree T Z) : PairTree T Z :=
  match t with
  | .stop y => k y
  | .sample i next => .sample i (fun o => (next o).bind k)

theorem expect_bind (p : OutcomeLaw T) (t : PairTree T Y) (k : Y → PairTree T Z)
    (f : Z → ℝ) : (t.bind k).expect p f = t.expect p (fun y => (k y).expect p f) := by
  induction t with
  | stop y => rfl
  | sample i t ih => simp only [bind,expect,ih]

theorem atDepth_bind (p : OutcomeLaw T) (t : PairTree T Y) (k : Y → PairTree T Z)
    (f : ℕ → Z → ℝ) : (t.bind k).atDepth p f =
      t.atDepth p (fun d y => (k y).atDepth p (fun e z => f (d+e) z)) := by
  induction t generalizing f with
  | stop y => simp [bind,atDepth]
  | sample i t ih =>
    simp only [bind,atDepth,ih]
    refine Finset.sum_congr rfl fun o _ => congrArg (fun v => p.mass i o * v) ?_
    congr 1
    funext n y
    congr 1
    funext e z
    congr 1
    omega

end PairTree
end PairedDiscordance
