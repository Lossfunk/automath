import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
namespace MergeableSplit
open scoped BigOperators

abbrev Node (h : ℕ) := Σ d : Fin (h+1), Fin (2^d.val)
def depth {h : ℕ} (v : Node h) := v.1.val
def pos {h : ℕ} (v : Node h) := v.2.val
def width {h : ℕ} (v : Node h) := 2^(h-depth v)
def lo {h : ℕ} (v : Node h) := pos v * width v
def hi {h : ℕ} (v : Node h) := (pos v+1) * width v
def root (h : ℕ) : Node h := ⟨0,⟨0,by simp⟩⟩

theorem ext_node {h : ℕ} {u v : Node h} (hd : depth u=depth v) (hp : pos u=pos v) : u=v := by
  cases u with
  | mk d i =>
    cases v with
    | mk e j =>
      have : d=e := Fin.ext hd
      subst e
      have : i=j := Fin.ext hp
      subst j
      rfl

theorem root_unique {h : ℕ} {v : Node h} (hd : depth v=0) : v=root h := by
  apply ext_node hd
  have hv := v.2.isLt
  change pos v<2^depth v at hv
  rw [hd] at hv
  simp [root,pos] at hv ⊢
  omega

theorem depth_le {h : ℕ} (v : Node h) : depth v≤h := by
  have hv := v.1.isLt
  unfold depth
  omega

def leaf (h : ℕ) (x : Fin (2^h)) : Node h := ⟨⟨h, by omega⟩,x⟩

theorem leaf_ok {h : ℕ} (x : Fin (2^h)) :
    lo (leaf h x)≤x.val ∧ x.val<hi (leaf h x) := by
  simp [leaf,lo,hi,pos,width,depth]

def parent {h : ℕ} (v : Node h) : Node h :=
  ⟨⟨depth v-1,by have := depth_le v; omega⟩,
    ⟨pos v/2,by
      change pos v/2 < 2^(depth v-1)
      have hv := v.2.isLt
      change pos v<2^depth v at hv
      by_cases hd : depth v=0
      · rw [hd] at hv ⊢
        simp only [pow_zero,Nat.zero_sub] at hv ⊢
        omega
      · have ee : depth v=(depth v-1)+1 := by omega
        nth_rw 1 [ee] at hv
        rw [pow_succ] at hv
        omega⟩⟩

def child {h : ℕ} (v : Node h) (hv : depth v<h) (b : Fin 2) : Node h :=
  ⟨⟨depth v+1,by omega⟩,⟨2*pos v+b.val,by
    have hp := v.2.isLt
    change pos v<2^depth v at hp
    rw [pow_succ]
    have hb := b.isLt
    omega⟩⟩

@[simp] theorem parent_depth {h : ℕ} (v : Node h) : depth (parent v)=depth v-1 := rfl
@[simp] theorem parent_pos {h : ℕ} (v : Node h) : pos (parent v)=pos v/2 := rfl
@[simp] theorem child_depth {h : ℕ} (v : Node h) (hv : depth v<h) (b : Fin 2) :
    depth (child v hv b)=depth v+1 := rfl
@[simp] theorem child_pos {h : ℕ} (v : Node h) (hv : depth v<h) (b : Fin 2) :
    pos (child v hv b)=2*pos v+b.val := rfl

theorem child_ne {h : ℕ} (v : Node h) (hv : depth v<h) (b : Fin 2) : child v hv b ≠ v := by
  intro he
  have hh := congrArg depth he
  simp at hh

theorem parent_child {h : ℕ} (v : Node h) (hv : depth v<h) (b : Fin 2) :
    parent (child v hv b)=v := by
  apply ext_node <;> simp
  have hb := b.isLt
  omega

theorem child_bit {h : ℕ} (v : Node h) (hv : 0<depth v) :
    ∃ (hp : depth (parent v)<h) (b : Fin 2), child (parent v) hp b = v := by
  have hd := depth_le v
  refine ⟨by simp; omega,⟨pos v%2,by omega⟩,?_⟩
  apply ext_node <;> simp <;> omega

theorem same_parent {h : ℕ} {u v : Node h} {hu : depth u<h} {hv : depth v<h} {a b : Fin 2}
    (hh : child u hu a=child v hv b) : u=v := by
  simpa only [parent_child] using congrArg parent hh

theorem two_children_ne {h : ℕ} (v : Node h) (hv : depth v<h) : child v hv 0≠child v hv 1 := by
  intro hh
  have e := congrArg pos hh
  norm_num at e

theorem child_contained {h : ℕ} (v : Node h) (hv : depth v<h) (b : Fin 2) :
    lo v≤lo (child v hv b) ∧ hi (child v hv b)≤hi v := by
  have ee : h-depth v=(h-(depth v+1))+1 := by omega
  have hw : width v=width (child v hv b)*2 := by simp [width]; rw [ee,pow_succ]
  unfold lo hi
  rw [hw,child_pos]
  have hb := b.isLt
  constructor
  · rw [← Nat.mul_assoc,Nat.mul_comm (pos v) _] -- ring handles order of factors
    nlinarith
  · nlinarith [Nat.mul_le_mul_right (width (child v hv b)) (show 2*pos v+b.val+1≤(pos v+1)*2 by omega)]

theorem unique_at_depth {h j : ℕ} {u v : Node h} (hd : depth u=depth v)
    (hu : lo u<j ∧ j<hi u) (hv : lo v<j ∧ j<hi v) : u=v := by
  have hw : width u=width v := by simp [width,hd]
  apply ext_node hd
  by_contra hn
  rcases lt_or_gt_of_ne hn with he|he
  · have hh : hi u≤lo v := by
      unfold hi lo
      rw [hw]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  · have hh : hi v≤lo u := by
      unfold hi lo
      rw [hw]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

theorem crossing_internal {h j : ℕ} {v : Node h} (hv : lo v<j ∧ j<hi v) : depth v<h := by
  have hd := depth_le v
  by_contra hn
  have he : depth v=h := by omega
  have hw : width v=1 := by simp [width,he]
  simp [lo,hi,hw] at hv
  omega

end MergeableSplit
