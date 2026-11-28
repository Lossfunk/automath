import CutCost
import Debias
import Mathlib.Data.Fintype.Option

noncomputable section
open scoped BigOperators
namespace PairedDiscordance

structure Seeded (T Y : Type) where
  Seed : Type
  finite : Fintype Seed
  weight : Seed → ℝ
  nonneg : ∀ s, 0 ≤ weight s
  total : @Finset.sum Seed ℝ _ (@Finset.univ Seed finite) weight = 1
  tree : Seed → PairTree T Y

namespace Seeded
variable {T Y Z : Type}

attribute [instance] Seeded.finite

def eval (P : OutcomeLaw T) (a : Seeded T Y) (f : Y → ℝ) :=
  ∑ s : a.Seed, a.weight s * (a.tree s).expect P f

def depth (P : OutcomeLaw T) (a : Seeded T Y) :=
  ∑ s : a.Seed, a.weight s * (a.tree s).atDepth P (fun n _ => (n:ℝ))

def capped (a : Seeded T Y) (b : ℕ) : Prop := ∀ s, (a.tree s).Capped b

def cut (a : Seeded T Y) (b : ℕ) : Seeded T (Option Y) :=
  ⟨a.Seed,a.finite,a.weight,a.nonneg,a.total,fun s => (a.tree s).cut b⟩

theorem capped_cut (a : Seeded T Y) (b : ℕ) : (a.cut b).capped b :=
  fun s => PairTree.cut_capped (a.tree s) b

theorem eval_const (P : OutcomeLaw T) (a : Seeded T Y) (c : ℝ) :
    a.eval P (fun _ => c) = c := by
  simp only [eval,PairTree.expect_const,← Finset.sum_mul,a.total,one_mul]

theorem eval_add (P : OutcomeLaw T) (a : Seeded T Y) (f g : Y → ℝ) :
    a.eval P (fun y => f y+g y) = a.eval P f + a.eval P g := by
  simp only [eval,PairTree.expect_add,mul_add,Finset.sum_add_distrib]

theorem eval_smul (P : OutcomeLaw T) (a : Seeded T Y) (c : ℝ) (f : Y → ℝ) :
    a.eval P (fun y => c * f y) = c * a.eval P f := by
  simp only [eval,PairTree.expect_smul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem eval_mono (P : OutcomeLaw T) (a : Seeded T Y) (f g : Y → ℝ)
    (h : ∀ y, f y ≤ g y) : a.eval P f ≤ a.eval P g :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    (PairTree.expect_mono P f g h _) (a.nonneg s)

theorem cut_bad_le (P : OutcomeLaw T) (a : Seeded T Y) (b : ℕ) (hb : 0 < b)
    (good : Y → Prop) :
    (a.cut b).eval P (ind fun x => ¬ x.elim False good) ≤
      a.eval P (ind fun y => ¬ good y) + a.depth P/(b:ℝ) := by
  unfold eval depth
  simp only [cut]
  calc
    _ ≤ ∑ s : a.Seed, a.weight s *
        ((a.tree s).expect P (ind (fun y => ¬ good y)) +
          (a.tree s).atDepth P (fun n _ => (n:ℝ))/(b:ℝ)) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (PairTree.cut_failure_le P (a.tree s) b hb good) (a.nonneg s)
    _ = _ := by simp only [mul_add,Finset.sum_add_distrib,← mul_div_assoc,Finset.sum_div]

def pure (T : Type) (y : Y) : Seeded T Y where
  Seed := Unit
  finite := inferInstance
  weight _ := 1
  total := by simp
  nonneg _ := zero_le_one
  tree _ := .stop y

def map {W : Type} (a : Seeded T Y) (f : Y → W) : Seeded T W :=
  ⟨a.Seed,a.finite,a.weight,a.nonneg,a.total,fun s => (a.tree s).bind (fun y => .stop (f y))⟩

def zip {W : Type} (a : Seeded T Y) (b : Seeded T Z) (f : Y → Z → W) : Seeded T W where
  Seed := a.Seed × b.Seed
  finite := inferInstance
  weight p := a.weight p.1 * b.weight p.2
  nonneg p := mul_nonneg (a.nonneg p.1) (b.nonneg p.2)
  total := by simp only [Fintype.sum_prod_type,← Finset.mul_sum,b.total,mul_one,a.total]
  tree p := (a.tree p.1).bind (fun y => (b.tree p.2).bind (fun z => .stop (f y z)))

theorem eval_pure (P : OutcomeLaw T) (y : Y) (f : Y → ℝ) :
    (pure T y).eval P f=f y := by simp [pure,eval,PairTree.expect]

theorem depth_pure (P : OutcomeLaw T) (y : Y) :
    (pure T y).depth P=0 := by simp [pure,depth,PairTree.atDepth]

theorem eval_map {W : Type} (P : OutcomeLaw T) (a : Seeded T Y) (f : Y → W) (g : W → ℝ) :
    (a.map f).eval P g=a.eval P (fun y => g (f y)) := by
  simp only [eval,map,PairTree.expect_bind,PairTree.expect]

theorem eval_zip {W : Type} (P : OutcomeLaw T) (a : Seeded T Y) (b : Seeded T Z)
    (f : Y → Z → W) (g : W → ℝ) :
    (a.zip b f).eval P g = a.eval P (fun y => b.eval P (fun z => g (f y z))) := by
  have sumlin (s : a.Seed) (u : b.Seed → Y → ℝ) :
      (a.tree s).expect P (fun y => ∑ j : b.Seed, b.weight j * u j y) =
        ∑ j : b.Seed, b.weight j * (a.tree s).expect P (u j) := by
    induction (Finset.univ : Finset b.Seed) using Finset.cons_induction with
    | empty => simp [PairTree.expect_const]
    | cons j J hj ih => simp only [Finset.sum_cons,PairTree.expect_add,PairTree.expect_smul,ih]
  simp only [eval,zip,Fintype.sum_prod_type,PairTree.expect_bind,PairTree.expect,sumlin,
    ← Finset.mul_sum,mul_assoc]

theorem depth_zip {W : Type} (P : OutcomeLaw T) (a : Seeded T Y) (b : Seeded T Z)
    (f : Y → Z → W) :
    (a.zip b f).depth P = a.depth P + b.depth P := by
  simp only [depth,zip,Fintype.sum_prod_type,PairTree.atDepth_bind,PairTree.atDepth,
    Nat.add_zero,Nat.cast_add,PairTree.atDepth_add,PairTree.atDepth_const]
  simp only [mul_add,Finset.sum_add_distrib,← mul_assoc,← Finset.sum_mul,← Finset.mul_sum]
  simp only [mul_assoc,mul_comm (b.weight _) ((a.tree _).atDepth P (fun n _ => (n:ℝ))),
    ← Finset.mul_sum,b.total,mul_one,← Finset.sum_mul,a.total,one_mul]

end Seeded
end PairedDiscordance
