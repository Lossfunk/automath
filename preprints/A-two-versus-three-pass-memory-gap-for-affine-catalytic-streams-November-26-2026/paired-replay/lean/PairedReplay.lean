import SignRank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators

namespace Catalytic
open scoped BigOperators

variable {F A : Type*} [Field F]

def pairIndex {p : ℕ} (t : Fin (2*p)) : Fin p :=
  ⟨t.val/2, by have := t.isLt; omega⟩

def stepSign {p : ℕ} (u : Fin p) (t : Fin (2*p)) : F :=
  if u.val < t.val/2 + t.val%2 then -1 else 1

theorem step_after {p : ℕ} {s t : Fin (2*p)} (hst : s < t) :
    stepSign (F := F) (pairIndex t) s = 1 := by
  unfold stepSign pairIndex
  have hst' : s.val<t.val := hst
  have hh : ¬t.val/2 < s.val/2+s.val%2 := by omega
  simp [hh]

theorem step_before {p : ℕ} {s t : Fin (2*p)} (hst : s < t) :
    stepSign (F := F) (pairIndex s) t = -1 := by
  unfold stepSign pairIndex
  have hst' : s.val<t.val := hst
  have hh : s.val/2<t.val/2+t.val%2 := by omega
  simp [hh]

def hyperKernel {h : ℕ} (a b : A → Fin h → F) (x y : A) : F :=
  ∑ q : Fin h, (a x q * b y q + a y q * b x q)

def uPair {h p : ℕ} (b : A → Fin h → F) (t : Fin (2*p)) (x : A)
    (w : Fin (h*p)) : F :=
  let v : Fin h × Fin p := finProdFinEquiv.symm w
  b x v.1 * stepSign v.2 t

def lPair {h p : ℕ} (a : A → Fin h → F) (t : Fin (2*p)) (x : A)
    (w : Fin (h*p)) : F :=
  let v : Fin h × Fin p := finProdFinEquiv.symm w
  if v.2 = pairIndex t then a x v.1 else 0

theorem pair_dot {h p : ℕ} (a b : A → Fin h → F) (t s : Fin (2*p)) (x y : A) :
    (∑ r : Fin (h*p), lPair a t x r * uPair b s y r) =
      ∑ q : Fin h, a x q * (b y q * stepSign (pairIndex t) s) := by
  rw [← Equiv.sum_comp finProdFinEquiv]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro q _
  simp only [lPair,uPair,Equiv.symm_apply_apply,ite_mul,zero_mul,Finset.sum_ite_eq']
  simp

theorem pair_symplectic {h p : ℕ} (a b : A → Fin h → F)
    {s t : Fin (2*p)} (hst : s<t) (x y : A) :
    symplOp (uPair b) (lPair a) s t x y = hyperKernel a b x y := by
  unfold symplOp sympl hyperKernel
  rw [Finset.sum_sub_distrib]
  simp_rw [mul_comm (uPair b s x _),mul_comm (uPair b t y _)]
  rw [pair_dot, pair_dot]
  simp only [step_after hst, step_before hst, mul_one, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- A unary correction accounting for pass one reading immediately after its write. -/
def immediate {h p : ℕ} (a b : A → Fin h → F) (t : Fin (2*p)) (x : A) : F :=
  ∑ r : Fin (h*p), lPair a t x r * uPair b t x r

theorem paired_replay {h p : ℕ} (a b : A → Fin h → F)
    (dirty : Fin (h*p) → F) (x : Fin (2*p) → A) :
    replayOutput (uPair b) (lPair a) (immediate a b) dirty x =
      orderedPairs (fun _ _ => hyperKernel a b) x := by
  rw [replay_identity]
  simp only [immediate, sub_self, Finset.sum_const_zero, zero_add]
  unfold orderedPairs
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with h
  · exact pair_symplectic a b h _ _
  · rfl

/-- Direct reading convention: add the current write first on pass 1;
    subtract the current write after reading on pass 2. -/
def immediateReplay {h p : ℕ} (a b : A → Fin h → F)
    (dirty : Fin (h*p) → F) (x : Fin (2*p) → A) : F :=
  (∑ i, ∑ r : Fin (h*p), lPair a i (x i) r *
    (dirty r + prefixRegister (uPair b) x i r + uPair b i (x i) r)) -
  (∑ i, ∑ r : Fin (h*p), lPair a i (x i) r *
    (dirty r + wholeRegister (uPair b) x r - prefixRegister (uPair b) x i r))

theorem immediate_exact {h p : ℕ} (a b : A → Fin h → F)
    (dirty : Fin (h*p) → F) (x : Fin (2*p) → A) :
    immediateReplay a b dirty x = orderedPairs (fun _ _ => hyperKernel a b) x := by
  rw [← paired_replay a b dirty x]
  unfold immediateReplay replayOutput immediate
  simp only [mul_add, Finset.sum_add_distrib]
  ring

theorem translation_restores {h p : ℕ} (b : A → Fin h → F)
    (dirty : Fin (h*p) → F) (x : Fin (2*p) → A) (r : Fin (h*p)) :
    dirty r + wholeRegister (uPair b) x r - wholeRegister (uPair b) x r = dirty r := by ring

#print axioms immediate_exact
#print axioms translation_restores
end Catalytic
