import Oriented
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators

noncomputable section
open scoped BigOperators
namespace RelativeBoundary

variable {E : Type*} [LinearOrder E]
open Saturation

theorem filter_erase_same (s : Finset E) (x y : E) :
    ((s.erase x).filter (· < y)) = (s.filter (· < y)).erase x := by
  ext a
  simp only [Finset.mem_filter,Finset.mem_erase]
  tauto

theorem count_delete_below {s : Finset E} {x y : E} (hx : x∈s) (h : x<y) :
    ltCount (s.erase x) y + 1 = ltCount s y := by
  unfold ltCount
  rw [filter_erase_same]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hx,h⟩)

theorem count_delete_above {s : Finset E} {x y : E} (h : x≤y) :
    ltCount (s.erase y) x = ltCount s x := by
  unfold ltCount
  rw [filter_erase_same,Finset.erase_eq_of_not_mem]
  simp [not_lt.mpr h]

theorem sign_cancel_below {s : Finset E} {x y : E} (hx : x∈s) (h : x<y) :
    parity (ltCount s x) * parity (ltCount (s.erase x) y) =
      -(parity (ltCount s y) * parity (ltCount (s.erase y) x)) := by
  rw [count_delete_above h.le,← count_delete_below hx h]
  unfold parity
  rw [pow_succ]
  ring

theorem sign_cancel {s : Finset E} {x y : E} (hx : x∈s) (hy : y∈s) (hn : x≠y) :
    parity (ltCount s x) * parity (ltCount (s.erase x) y) =
      -(parity (ltCount s y) * parity (ltCount (s.erase y) x)) := by
  rcases lt_or_gt_of_ne hn with h|h
  · exact sign_cancel_below hx h
  · have h' := sign_cancel_below hy h
    rw [h',neg_neg]

abbrev Vec (E : Type*) := Finset E →₀ ℤ
variable (keep : Finset E → Prop) [DecidablePred keep]

def unit (s : Finset E) (a : ℤ) : Vec E :=
  if keep s then Finsupp.single s a else 0

def dCol (s : Finset E) : Vec E :=
  ∑ x ∈ s, unit keep (s.erase x) (parity (ltCount s x))

def linCol (s : Finset E) : ℤ →+ Vec E :=
  { toFun := fun k => k • dCol keep s
    map_zero' := zero_zsmul _
    map_add' := fun a b => add_zsmul _ a b }

def boundary : Vec E →+ Vec E := Finsupp.liftAddHom (linCol keep)

theorem boundary_single (s : Finset E) (a : ℤ) :
    boundary keep (Finsupp.single s a) = a • dCol keep s := by
  rw [boundary,Finsupp.liftAddHom_apply_single]
  rfl

theorem forgotten_zero (s : Finset E)
    (mono : ∀ {a b},a⊆b → keep a → keep b) (hs : ¬ keep s) :
    dCol keep s=0 := by
  apply Finset.sum_eq_zero
  intro x _
  simp only [unit,if_neg (fun h => hs (mono (Finset.erase_subset _ _) h))]

theorem boundary_unit (s : Finset E) (a : ℤ)
    (mono : ∀ {a b},a⊆b → keep a → keep b) :
    boundary keep (unit keep s a) = a • dCol keep s := by
  unfold unit
  by_cases hs : keep s
  · simp [hs,boundary_single]
  · simp [hs,forgotten_zero keep s mono hs,zsmul_zero]

theorem scalar_unit (s : Finset E) (a b : ℤ) :
    a • unit keep s b = unit keep s (a*b) := by
  unfold unit
  split
  · rw [Finsupp.smul_single,zsmul_eq_mul]
    rfl
  · exact zsmul_zero _

theorem neg_unit (s : Finset E) (a : ℤ) :
    unit keep s (-a) = -(unit keep s a) := by
  unfold unit
  split <;> simp

theorem zsmul_finsum (a : ℤ) (f : E → Vec E) (s : Finset E) :
    a • (∑ x ∈ s,f x) = ∑ x ∈ s,a • f x := by
  let h : Vec E →+ Vec E :=
    { toFun := fun z => a • z
      map_zero' := zsmul_zero _
      map_add' := fun x y => zsmul_add x y a }
  exact map_sum h _ _

theorem eraseComm (s : Finset E) (x y : E) :
    (s.erase x).erase y=(s.erase y).erase x := by
  ext a
  simp only [Finset.mem_erase]
  tauto

theorem twice_column (s : Finset E)
    (mono : ∀ {a b},a⊆b → keep a → keep b) :
    boundary keep (dCol keep s) = 0 := by
  have he :
      boundary keep (dCol keep s) =
        ∑ x ∈ s, ∑ y ∈ s,
          if x=y then (0:Vec E) else unit keep ((s.erase x).erase y)
            (parity (ltCount s x) * parity (ltCount (s.erase x) y)) := by
    simp only [dCol,map_sum,boundary_unit keep _ _ mono]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [zsmul_finsum,scalar_unit]
    rw [← Finset.sum_erase_add _ _ hx]
    simp only [if_true,add_zero]
    apply Finset.sum_congr rfl
    intro y hy
    simp only [if_neg (Finset.ne_of_mem_erase hy).symm]
  let f : E→E→Vec E := fun x y =>
    if x=y then 0 else unit keep ((s.erase x).erase y)
      (parity (ltCount s x) * parity (ltCount (s.erase x) y))
  have hflip (x : E) (hx : x∈s) (y : E) (hy : y∈s) : f x y= -f y x := by
    by_cases h : x=y
    · subst y; simp [f]
    · simp only [f,if_neg h,if_neg (Ne.symm h)]
      rw [eraseComm,sign_cancel hx hy h,neg_unit]
  have hsum : (∑ x ∈ s, ∑ y ∈ s, f x y) = -(∑ x ∈ s, ∑ y ∈ s, f x y) := by
    calc
      _ = ∑ x ∈ s, ∑ y ∈ s, -f y x := Finset.sum_congr rfl (fun x hx =>
        Finset.sum_congr rfl (fun y hy => hflip x hx y hy))
      _ = _ := by simp only [Finset.sum_neg_distrib]; rw [Finset.sum_comm]
  rw [he]
  change (∑ x ∈ s, ∑ y ∈ s, f x y) = 0
  ext a
  have h := congrArg (fun g : Vec E => g a) hsum
  change (∑ x ∈ s, ∑ y ∈ s, f x y) a =
    (-(∑ x ∈ s, ∑ y ∈ s, f x y)) a at h
  simp only [Finsupp.neg_apply,Finsupp.zero_apply] at h ⊢
  omega

end RelativeBoundary
#print axioms RelativeBoundary.twice_column
