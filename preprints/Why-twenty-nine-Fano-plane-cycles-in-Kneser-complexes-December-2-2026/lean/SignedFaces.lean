import AcyclicDet
import MatchedBlock
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Powerset

open scoped BigOperators
namespace KneserIntegral.SignedFaces

variable {I : Type*} [LinearOrder I]

def rank (a : Finset I) (i : I) : ℕ := (a.filter (fun j => j < i)).card

def sign (a : Finset I) (i : I) : ℤ := (-1)^rank a i

def coeff (a b : Finset I) : ℤ :=
  ∑ i ∈ b, if a=b.erase i then sign b i else 0

theorem sign_unit (b : Finset I) (i : I) : IsUnit (sign b i) :=
  (isUnit_one.neg : IsUnit (-1:ℤ)).pow _

theorem coeff_of_erase (b : Finset I) {i : I} (hi : i ∈ b) :
    coeff (b.erase i) b = sign b i := by
  unfold coeff
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp
  · intro j _ hne
    simp [Finset.erase_inj b hi,Ne.symm hne]

theorem coeff_support {a b : Finset I} (h : coeff a b ≠ 0) :
    ∃ i ∈ b, a=b.erase i := by
  classical
  by_cases he : ∃ i ∈ b, a=b.erase i
  · exact he
  · push_neg at he
    exfalso
    apply h
    unfold coeff
    apply Finset.sum_eq_zero
    intro i hi
    simp [he i hi]

theorem rank_erase_lower {b : Finset I} {i j : I} (hi : i ∈ b) (hij : i<j) :
    rank (b.erase i) j + 1 = rank b j := by
  unfold rank
  rw [Finset.filter_erase]
  have hm : i ∈ b.filter (fun k => k<j) := Finset.mem_filter.mpr ⟨hi,hij⟩
  have hc := Finset.card_erase_of_mem hm
  have hp := Finset.card_pos.mpr ⟨i,hm⟩
  omega

theorem rank_erase_higher {b : Finset I} {i j : I} (hij : ¬i<j) :
    rank (b.erase i) j = rank b j := by
  unfold rank
  rw [Finset.filter_erase,Finset.erase_eq_of_not_mem]
  simp [hij]

theorem signed_commute {b : Finset I} {i j : I}
    (hi : i ∈ b) (hj : j ∈ b) (hne : i≠j) :
    sign b i * sign (b.erase i) j = -(sign b j * sign (b.erase j) i) := by
  rcases lt_or_gt_of_ne hne with h|h
  · have ha := rank_erase_lower hi h
    have hb := rank_erase_higher (b:=b) (not_lt_of_ge h.le)
    unfold sign
    rw [hb,← ha,pow_succ]
    ring
  · have ha := rank_erase_lower hj h
    have hb := rank_erase_higher (b:=b) (not_lt_of_ge h.le)
    unfold sign
    rw [hb,← ha,pow_succ]
    ring

def twoTerm (a b : Finset I) (i j : I) : ℤ :=
  if i=j then 0
  else if a=(b.erase i).erase j then sign b i * sign (b.erase i) j else 0

theorem twoTerm_swap (a b : Finset I) {i j : I} (hi : i∈b) (hj : j∈b) :
    twoTerm a b i j = -twoTerm a b j i := by
  by_cases h : i=j
  · subst j
    simp [twoTerm]
  · simp only [twoTerm,h,Ne.symm h,if_false]
    rw [show (b.erase j).erase i = (b.erase i).erase j by exact Finset.erase_right_comm]
    split
    · exact signed_commute hi hj h
    · simp

theorem signed_double_sum (a b : Finset I) :
    (∑ i ∈ b, ∑ j ∈ b, twoTerm a b i j) = 0 := by
  let T : ℤ := ∑ i ∈ b, ∑ j ∈ b, twoTerm a b i j
  have he : T = -T := by
    unfold T
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    exact twoTerm_swap _ _ hi hj
  change T=0
  omega

variable (F : Finset I → Prop)
abbrev Face := {a : Finset I // F a}

variable [Fintype I]
noncomputable instance faceFintype : Fintype (Face F) := Fintype.ofFinite _

noncomputable def diffMatrix : Matrix (Face F) (Face F) ℤ :=
  fun a b => coeff a.val b.val

theorem mul_entry (closed : ∀ b, F b → ∀ i, F (b.erase i))
    (a b : Face F) :
    (diffMatrix F * diffMatrix F) a b =
      ∑ i ∈ b.val, ∑ j ∈ b.val, twoTerm a.val b.val i j := by
  classical
  simp only [Matrix.mul_apply,diffMatrix]
  conv_lhs =>
    enter [2, x, 2]
    rw [coeff]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  let u : Face F := ⟨b.val.erase i,closed b.val b.property i⟩
  rw [Finset.sum_eq_single u]
  · have h : u.val = b.val.erase i := rfl
    rw [if_pos h,coeff,Finset.sum_mul]
    conv_rhs => rw [← Finset.sum_erase_add _ _ hi]
    simp only [twoTerm,if_true,add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    have hn : i≠j := Ne.symm (Finset.ne_of_mem_erase hj)
    simp only [h,hn,if_false]
    split <;> simp [mul_comm]
  · intro v _ hv
    have hn : v.val ≠ b.val.erase i := fun he => hv (Subtype.ext he)
    simp [hn]
  · simp

theorem matrix_square (closed : ∀ b, F b → ∀ i, F (b.erase i)) :
    diffMatrix F * diffMatrix F = 0 := by
  ext a b
  rw [mul_entry F closed]
  exact signed_double_sum _ _

noncomputable def complex (closed : ∀ b, F b → ∀ i, F (b.erase i)) :
    SquareZero.Complex ℤ (Face F → ℤ) where
  d := (diffMatrix F).mulVecLin
  square x := by
    change ((diffMatrix F).mulVecLin.comp (diffMatrix F).mulVecLin) x=0
    simp [← Matrix.mulVecLin_mul,matrix_square F closed]

end KneserIntegral.SignedFaces
#print axioms KneserIntegral.SignedFaces.matrix_square
