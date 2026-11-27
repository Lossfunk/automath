import Features
import Mathlib.Order.Interval.Finset.Fin

namespace Catalytic
open scoped BigOperators
variable {F : Type*} [Field F]

def baseline {I : Type*} (x : Option I) : F :=
  match x with
  | none => 1
  | some _ => 0

def centerVec {I : Type*} [DecidableEq I] (c : F) (x : Option I) (q : I) : F :=
  match x with
  | none => 0
  | some b => oneHot b q+c

theorem oneHot_sum {I : Type*} [Fintype I] [DecidableEq I] (x : I) :
    (∑ q : I, oneHot (F := F) x q)=1 := by
  classical
  simp [oneHot,Finset.sum_ite_eq]

theorem center_dot {I : Type*} [Fintype I] [DecidableEq I]
    (c : F) (hc : 2*c+(Fintype.card I : F)*c^2=1) (x y : Option I) :
    (∑ q : I, centerVec c x q * centerVec c y q) =
      oneHot x y - baseline x - baseline y + 1 := by
  cases x with
  | none =>
    cases y <;> simp [centerVec,oneHot,baseline]
  | some a =>
    cases y with
    | none => simp [centerVec,oneHot,baseline]
    | some b =>
      have he (q : I) : (oneHot a q+c)*(oneHot b q+c) =
          oneHot a q*oneHot b q + c*oneHot a q + c*oneHot b q + c^2 := by ring
      simp only [centerVec]
      simp_rw [he,Finset.sum_add_distrib]
      rw [oneHot_dot,← Finset.mul_sum, oneHot_sum, ← Finset.mul_sum,oneHot_sum]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
      simp only [baseline,sub_zero,oneHot,Option.some.injEq]
      linear_combination hc

def correction {I : Type*} {m : ℕ} (x : Fin m → Option I) : F :=
  ∑ j : Fin m, (((m-1 : ℕ) : F) * baseline (x j) - (j.val : F))

theorem baseline_pairs {I : Type*} {m : ℕ} (x : Fin m → Option I) :
    orderedPairs (fun (_ _ : Fin m) a b => baseline (F := F) a + baseline b - 1) x =
      correction x := by
  have hLeft (s : Fin m) :
      (∑ t : Fin m, if s<t then baseline (F := F) (x s) else 0) =
        (((m-1-s.val : ℕ) : F) * baseline (x s)) := by
    rw [← Finset.sum_filter]
    have hh : (Finset.univ.filter (fun t : Fin m => s<t))=Finset.Ioi s := by ext t; simp
    rw [hh]
    simp [Fin.card_Ioi,nsmul_eq_mul]
  have hRight (t : Fin m) :
      (∑ s : Fin m, if s<t then baseline (F := F) (x t) else 0) =
        (t.val : F)*baseline (x t) := by
    rw [← Finset.sum_filter]
    have hh : (Finset.univ.filter (fun s : Fin m => s<t))=Finset.Iio t := by ext s; simp
    rw [hh]
    simp [Fin.card_Iio,nsmul_eq_mul]
  have hOne (t : Fin m) :
      (∑ s : Fin m, if s<t then (1:F) else 0) = (t.val : F) := by
    rw [← Finset.sum_filter]
    have hh : (Finset.univ.filter (fun s : Fin m => s<t))=Finset.Iio t := by ext s; simp
    rw [hh]
    simp [Fin.card_Iio,nsmul_eq_mul]
  have he (s t : Fin m) :
      (if s<t then baseline (F := F) (x s)+baseline (x t)-1 else 0) =
        (if s<t then baseline (x s) else 0) +
        (if s<t then baseline (x t) else 0) -
        (if s<t then 1 else 0) := by split_ifs <;> simp
  unfold orderedPairs
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun s t => if s<t then baseline (F := F) (x t) else 0)]
  rw [Finset.sum_comm (f := fun s t : Fin m => if s<t then (1:F) else 0)]
  simp_rw [hLeft,hRight,hOne]
  unfold correction
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hc : ((m-1-j.val : ℕ) : F) + (j.val : F) = ((m-1 : ℕ) : F) := by
    rw [← Nat.cast_add,Nat.sub_add_cancel (by have := j.isLt; omega)]
  rw [← add_mul,hc]

theorem centered_exact {h p : ℕ} (i : F) (hi : i^2 = -1) (h₂ : (2:F) ≠ 0)
    (c : F) (hc : 2*c+(Fintype.card (PairSymbol h) : F)*c^2=1)
    (dirty : Fin (h*p) → F) (x : Fin (2*p) → Option (PairSymbol h)) :
    (2*p : ℕ)+2*(immediateReplay (splitA i (centerVec c)) (splitB i (centerVec c)) dirty x +
      correction x) = squareFrequency x := by
  rw [immediate_exact, ← baseline_pairs x, squareFrequency_pairs, Fintype.card_fin]
  congr 1
  congr 1
  unfold orderedPairs
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  by_cases hh : s<t
  · simp only [hh,if_true]
    rw [hyper_dot i hi h₂,center_dot c hc]
    change oneHot (x s) (x t) - baseline (x s) - baseline (x t) + 1 +
      (baseline (x s) + baseline (x t) - 1) = oneHot (x s) (x t)
    ring
  · simp [hh]

#print axioms centered_exact
end Catalytic

namespace Catalytic
open scoped BigOperators
variable {F A : Type*} [Field F]

theorem mirror_is_replay {m d : ℕ} (U L : Fin m → A → Fin d → F)
    (c : Fin m → A → F) (ini : Fin d → F) (x : Fin m → A) :
    generalReplay U (fun t a => -U t a) L (fun t a => -L t a) c ini x =
      replayOutput U L c ini x := by
  have he (i : Fin m) (r : Fin d) :
      prefixRegister (fun t a => -U t a) x i r = -prefixRegister U x i r := by
    unfold prefixRegister
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp [Pi.neg_apply]
  simp only [generalReplay,replayOutput,he,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,
    sub_eq_add_neg]

theorem centered_in_affine_model {h p : ℕ} (i : F) (hi : i^2 = -1) (h₂ : (2:F) ≠ 0)
    (c : F) (hc : 2*c+(Fintype.card (PairSymbol h) : F)*c^2=1) :
    ∃ (U R L M : Fin (2*p) → Option (PairSymbol h) → Fin (h*p) → F)
      (u : Fin (2*p) → Option (PairSymbol h) → F),
      (∀ x r, wholeRegister U x r + wholeRegister R x r = 0) ∧
      ∀ (dirty : Fin (h*p) → F) (x : Fin (2*p) → Option (PairSymbol h)),
        (2*p : ℕ)+2*generalReplay U R L M u dirty x = squareFrequency x := by
  let a : Option (PairSymbol h) → Fin h → F := splitA i (centerVec c)
  let b : Option (PairSymbol h) → Fin h → F := splitB i (centerVec c)
  let U : Fin (2*p) → Option (PairSymbol h) → Fin (h*p) → F := uPair b
  let L : Fin (2*p) → Option (PairSymbol h) → Fin (h*p) → F := lPair a
  let un (t : Fin (2*p)) (x : Option (PairSymbol h)) :=
    (((2*p-1 : ℕ) : F)*baseline x - (t.val : F))
  refine ⟨U,(fun t x => -U t x),L,(fun t x => -L t x),
    (fun t x => immediate a b t x + un t x),?_,?_⟩
  · intro x r
    simp [wholeRegister,Pi.neg_apply,Finset.sum_neg_distrib]
  · intro dirty x
    have he : generalReplay U (fun t x => -U t x) L (fun t x => -L t x)
        (fun t x => immediate a b t x + un t x) dirty x =
        immediateReplay a b dirty x + correction x := by
      rw [mirror_is_replay]
      unfold immediateReplay replayOutput immediate correction
      simp only [mul_add,Finset.sum_add_distrib,un,U,L]
      ring
    rw [he]
    exact centered_exact i hi h₂ c hc dirty x

#print axioms centered_in_affine_model
end Catalytic
