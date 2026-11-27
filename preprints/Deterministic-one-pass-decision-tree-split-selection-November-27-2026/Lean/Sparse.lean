import Compress
import Mathlib.Data.Finsupp.Single
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finset.Max
namespace MergeableSplit
open Finset
open scoped BigOperators

variable {h : ℕ}

def key (v : Node h) : ℕ := 2^depth v + pos v

theorem key_inj : Function.Injective (key (h:=h)) := by
  intro u v he
  have hb (x : Node h) : pos x < 2^depth x := x.2.isLt
  have hh {x y : Node h} (hd : depth x<depth y) : key x<key y := by
    have hp : 2^(depth x+1)≤2^depth y :=
      Nat.pow_le_pow_right (by decide : 0<2) (by omega)
    rw [pow_succ] at hp
    have hbx := hb x
    unfold key
    omega
  have hd : depth u=depth v := by
    rcases lt_trichotomy (depth u) (depth v) with hp|hp|hp
    · exact False.elim ((hh hp).ne he)
    · exact hp
    · exact False.elim ((hh hp).ne he.symm)
  have hq : pos u=pos v := by unfold key at he; rw [hd] at he; omega
  exact ext_node hd hq

instance : LinearOrder (Node h) := LinearOrder.lift' key key_inj

theorem direct_child (u : Node h) (hu : depth u<h) (b : Fin 2) : direct u (child u hu b) := by
  refine ⟨?_,parent_child u hu b⟩
  intro he
  have hd := congrArg depth he
  change depth u+1=0 at hd
  omega

theorem direct_iff_children (u : Node h) (hu : depth u<h) (v : Node h) :
    direct u v ↔ v=child u hu 0 ∨ v=child u hu 1 := by
  constructor
  · intro hv
    have hd := direct_depth hv
    obtain ⟨hp,b,he⟩ := child_bit v (by omega)
    have hpos : pos v=2*pos u+b.val := by
      have hh := congrArg pos he
      rw [child_pos,hv.2] at hh
      exact hh.symm
    by_cases h0 : b.val=0
    · left
      exact ext_node (by simp [hd]) (by simp [hpos,h0])
    · have h1 : b.val=1 := by have := b.isLt; omega
      right
      exact ext_node (by simp [hd]) (by simp [hpos,h1])
  · rintro (rfl|rfl)
    · exact direct_child u hu 0
    · exact direct_child u hu 1

theorem direct_sum_children (c : Node h→ℕ) (u : Node h) (hu : depth u<h) :
    directChildMass c u=c (child u hu 0)+c (child u hu 1) := by
  classical
  have hF : univ.filter (fun v : Node h=>direct u v) = {child u hu 0,child u hu 1} := by
    ext v
    simp [direct_iff_children u hu v]
  unfold directChildMass
  change (∑ v,if direct u v then c v else 0)=_
  rw [← Finset.sum_filter,hF,Finset.sum_pair (two_children_ne u hu)]

abbrev Sparse (h : ℕ) := Node h →₀ ℕ

def sparseTotal (c : Sparse h) : ℕ := c.sum (fun _ w=>w)

theorem sparseTotal_eq (c : Sparse h) : sparseTotal c=∑ v,c v :=
  Finsupp.sum_fintype _ _ (by intro; rfl)

def sparseKids (c : Sparse h) (u : Node h) : ℕ :=
  if hu : depth u<h then c (child u hu 0)+c (child u hu 1) else 0

theorem sparseKids_eq (c : Sparse h) (u : Node h) : sparseKids c u=directChildMass c u := by
  unfold sparseKids
  split
  · next hu => exact (direct_sum_children c u hu).symm
  · next hu =>
    unfold directChildMass
    symm
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : direct u v
    · have hh := direct_depth hv
      have := depth_le v
      omega
    · change (if direct u v then c v else 0)=0
      simp [hv]

def addCounts (c d : Sparse h) : Sparse h where
  support := c.support ∪ d.support
  toFun v := c v+d v
  mem_support_toFun v := by
    simp only [Finset.mem_union,Finsupp.mem_support_iff]
    omega

@[simp] theorem addCounts_apply (c d : Sparse h) (v : Node h) :
    addCounts c d v=c v+d v := rfl

def eraseCount (c : Sparse h) (u : Node h) : Sparse h where
  support := c.support.erase u
  toFun v := if v=u then 0 else c v
  mem_support_toFun v := by
    by_cases h : v=u <;> simp [h,Finsupp.mem_support_iff]

def oneCount (u : Node h) (w : ℕ) : Sparse h where
  support := if w=0 then ∅ else {u}
  toFun v := if v=u then w else 0
  mem_support_toFun v := by
    by_cases hv : v=u <;> by_cases hw : w=0 <;> simp [hv,hw]

@[simp] theorem eraseCount_apply (c : Sparse h) (u v : Node h) :
    eraseCount c u v = (if v=u then 0 else c v) := rfl
@[simp] theorem oneCount_apply (u v : Node h) (w : ℕ) :
    oneCount u w v = (if v=u then w else 0) := rfl

def sparseMove (c : Sparse h) (u : Node h) : Sparse h :=
  if hu : depth u<h then
    addCounts (eraseCount (eraseCount (eraseCount c (child u hu 0)) (child u hu 1)) u)
      (oneCount u (c u+c (child u hu 0)+c (child u hu 1)))
  else c

theorem sparseMove_eq (c : Sparse h) {u : Node h} (hu : depth u<h) :
    (sparseMove c u : Node h→ℕ) = afterMove u c := by
  funext v
  rw [sparseMove,dif_pos hu,afterMove,direct_sum_children c u hu]
  simp only [addCounts_apply,eraseCount_apply,oneCount_apply,direct_iff_children u hu v]
  by_cases h0 : v=u
  · subst v
    simp only [if_pos rfl,zero_add,if_true]
    omega
  · have h0' := Ne.symm h0
    by_cases h1 : v=child u hu 0
    · simp [h0,h0',h1,child_ne u hu 0,Ne.symm (child_ne u hu 0)]
    · by_cases h2 : v=child u hu 1
      · simp [h0,h0',h1,h2,child_ne u hu 1,Ne.symm (child_ne u hu 1)]
      · simp [h0,h0',h1,h2]

theorem sparse_support_eq (c : Sparse h) : c.support = sizeSupport c := by
  ext v
  simp [sizeSupport,Finsupp.mem_support_iff,Nat.pos_iff_ne_zero]

theorem eligible_internal {K : ℕ} {c : Node h→ℕ} {u : Node h} (he : eligible K c u) :
    depth u<h := by
  by_contra hn
  have h0 : directChildMass c u=0 := by
    unfold directChildMass
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : direct u v
    · have hh := direct_depth hv
      have := depth_le v
      omega
    · change (if direct u v then c v else 0)=0
      simp [hv]
  have hp := he.1
  omega

def canMove (K : ℕ) (c : Sparse h) (u : Node h) : Prop :=
  0<sparseKids c u ∧ K*(c u+sparseKids c u)≤sparseTotal c
instance (K : ℕ) (c : Sparse h) (u : Node h) : Decidable (canMove K c u) := by
  unfold canMove; infer_instance

theorem canMove_iff (K : ℕ) (c : Sparse h) (u : Node h) :
    canMove K c u ↔ eligible K c u := by
  unfold canMove eligible
  rw [sparseKids_eq,sparseTotal_eq]

def parentsOfSupport (c : Sparse h) : Finset (Node h) := (c.support.erase (root h)).image parent

theorem parentsOfSupport_iff (c : Sparse h) (u : Node h) :
    u∈parentsOfSupport c ↔ 0<directChildMass c u := by
  classical
  constructor
  · intro hh
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hh
    have hnon : 0<c v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (mem_erase.mp hv).2)
    have ha : c v≤directChildMass c (parent v) := by
      have H := Finset.single_le_sum (f:=fun w =>
        if w≠root h ∧ parent w=parent v then c w else 0)
        (fun w _=>Nat.zero_le _) (mem_univ v)
      simpa [directChildMass,(mem_erase.mp hv).1] using H
    exact hnon.trans_le ha
  · intro hp
    obtain ⟨v,hv,hcv⟩ := positive_direct hp
    exact mem_image.mpr ⟨v,mem_erase.mpr ⟨hv.1,Finsupp.mem_support_iff.mpr hcv.ne'⟩,hv.2⟩

#print axioms sparseMove_eq
end MergeableSplit
