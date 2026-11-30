import ThreeValues
import Mathlib.Data.List.Nodup
import SquareRootGap

namespace FractionalSplits.Randomized
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def emit (labels : List I) (f : I → ℕ) : List I :=
  labels.flatMap (fun i => List.replicate (f i) i)

lemma hist_emit (labels : List I) (f : I → ℕ) (i : I) :
    hist (emit labels f) i = labels.count i * f i := by
  induction labels with
  | nil => simp [hist,emit]
  | cons a xs ih =>
    have h : emit (a::xs) f = List.replicate (f a) a ++ emit xs f := rfl
    rw [h]
    change (List.replicate (f a) a ++ emit xs f).count i = (a::xs).count i * f i
    rw [List.count_append]
    change _ + hist (emit xs f) i = _
    rw [ih]
    by_cases hx : a = i
    · subst a
      simp [List.count_replicate,List.count_cons,Nat.add_mul,Nat.add_comm]
    · simp [List.count_replicate,List.count_cons,hx,Ne.symm hx]

def block (f : I → ℕ) : List I := emit Finset.univ.toList f

@[simp] theorem hist_block (f : I → ℕ) (i : I) : hist (block f) i = f i := by
  rw [block,hist_emit]
  rw [List.count_eq_one_of_mem (Finset.nodup_toList (Finset.univ : Finset I)) (by simp)]
  simp

@[simp] lemma block_len (f : I → ℕ) : (block f).length = ∑ i, f i := by
  rw [← histogram_total]
  simp

def withLevel (v : Fin 3) (xs : List I) : List (Fin 3 × I) :=
  xs.map fun a => (v,a)

def prefixBlock (d : ℕ) (x : Bits d) : List (Fin 3 × Labels d) := withLevel 0 (block (block0 d x))
def suffixBlocks (d : ℕ) (y : Bits d) : List (Fin 3 × Labels d) :=
  withLevel 2 (block (block2 d)) ++ withLevel 1 (block (block1 d y))
def gadget (d : ℕ) (x y : Bits d) : List (Fin 3 × Labels d) :=
  suffixBlocks d y ++ prefixBlock d x

lemma leaf_append (xs ys : List (Fin 3 × I)) (c b : Bool) :
    leaf (xs ++ ys) c b = leaf xs c b ++ leaf ys c b := by
  simp [leaf,List.filterMap_append]

lemma leaf_level (v : Fin 3) (xs : List I) (c b : Bool) :
    leaf (withLevel v xs) c b = if decide (v.val ≤ (if c then 1 else 0)) != b then xs else [] := by
  by_cases h : decide (v.val ≤ (if c then 1 else 0)) != b <;>
    induction xs <;> simp_all [withLevel,leaf]

lemma block0_len (d : ℕ) (x : Bits d) : (block (block0 d x)).length = 3*d := by
  rw [block_len]
  exact_mod_cast (block_sizes d x).1
lemma block1_len (d : ℕ) (x : Bits d) : (block (block1 d x)).length = 3*d := by
  rw [block_len]
  exact_mod_cast (block_sizes d x).2.1
lemma block2_len (d : ℕ) : (block (block2 d)).length = 3*d := by
  rw [block_len]
  obtain ⟨_,_,h⟩ := block_sizes d (fun _ => false)
  exact_mod_cast h

theorem gadget_length (d : ℕ) (x y : Bits d) : (gadget d x y).length = 9*d := by
  simp only [gadget,suffixBlocks,prefixBlock,withLevel,List.length_append,List.length_map,block0_len,block1_len,block2_len]
  omega

lemma leaf00 (d : ℕ) (x y : Bits d) : leaf (gadget d x y) false false = block (block0 d x) := by
  simp [gadget,suffixBlocks,prefixBlock,leaf_append,leaf_level]
lemma leaf01 (d : ℕ) (x y : Bits d) : leaf (gadget d x y) false true = block (block2 d) ++ block (block1 d y) := by
  simp [gadget,suffixBlocks,prefixBlock,leaf_append,leaf_level]
lemma leaf10 (d : ℕ) (x y : Bits d) : leaf (gadget d x y) true false = block (block1 d y) ++ block (block0 d x) := by
  simp [gadget,suffixBlocks,prefixBlock,leaf_append,leaf_level]
lemma leaf11 (d : ℕ) (x y : Bits d) : leaf (gadget d x y) true true = block (block2 d) := by
  simp [gadget,suffixBlocks,prefixBlock,leaf_append,leaf_level]

lemma hist_append (xs ys : List I) (i : I) : hist (xs ++ ys) i = hist xs i + hist ys i :=
  List.count_append

def actualLoss (ys : List (Fin 3 × I)) (c : Bool) : ℝ :=
  mix (leftWeight ys c) (exactLeaf (leaf ys c false)) (exactLeaf (leaf ys c true))

lemma normalize_term {m t n : ℕ} (hm : 0 < m) :
    ((m:ℝ)/(n:ℝ)) * score (1/2) ((t:ℝ)/(m:ℝ)) =
      (t/(n:ℝ)) * (Real.log ((m:ℝ)/(t:ℝ)))^(1/2:ℝ) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  unfold score
  rw [one_div_div, ← mul_assoc]
  congr 1
  calc
    _ = ((m:ℝ)*(t:ℝ))/(n*(m:ℝ)) := div_mul_div_comm _ _ _ _
    _ = (t/(n:ℝ)) := by
      rw [mul_comm (m:ℝ) (t:ℝ), ← div_mul_div_comm, div_self hm'.ne', mul_one]

theorem exact_gadget_loss {d : ℕ} (hd : 0 < d) (x y : Bits d) (c : Bool) :
    actualLoss (gadget d x y) c = loss d (1/2) x y c := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have h36 : 3*d+3*d = 6*d := by omega
  have hweight0 : 1 - (3*(d:ℝ))/(9*d) = (6*(d:ℝ))/(9*d) := by
    field_simp [hd'.ne'] <;> ring
  have hweight1 : 1 - (6*(d:ℝ))/(9*d) = (3*(d:ℝ))/(9*d) := by
    field_simp [hd'.ne'] <;> ring
  cases c
  · simp only [actualLoss,leftWeight,gadget_length,mix,exactLeaf,empiricalScore,
      leaf00,leaf01,hist_append,hist_block,List.length_append,block0_len,block1_len,block2_len,h36,
      loss,Bool.false_eq_true,ite_false,leftCut, Finset.sum_add_distrib]
    push_cast
    rw [hweight0,Finset.mul_sum,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      simpa only [term,Nat.cast_mul,Nat.cast_ofNat] using
        (normalize_term (t := block0 d x i) (n := 9*d) (by omega : 0 < 3*d))
    · apply Finset.sum_congr rfl
      intro i _
      rw [add_comm (block2 d i : ℝ) (block1 d y i : ℝ)]
      simpa only [term,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using
        (normalize_term (t := block1 d y i + block2 d i) (n := 9*d) (by omega : 0 < 6*d))
  · simp only [actualLoss,leftWeight,gadget_length,mix,exactLeaf,empiricalScore,
      leaf10,leaf11,hist_append,hist_block,List.length_append,block0_len,block1_len,block2_len,h36,
      loss,ite_true,rightCut, Finset.sum_add_distrib]
    push_cast
    rw [hweight1,Finset.mul_sum,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [add_comm (block1 d y i : ℝ) (block0 d x i : ℝ)]
      simpa only [term,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using
        (normalize_term (t := block0 d x i + block1 d y i) (n := 9*d) (by omega : 0 < 6*d))
    · apply Finset.sum_congr rfl
      intro i _
      simpa only [term,Nat.cast_mul,Nat.cast_ofNat] using
        (normalize_term (t := block2 d i) (n := 9*d) (by omega : 0 < 3*d))

#print axioms gadget_length
#print axioms exact_gadget_loss

end
end FractionalSplits.Randomized
