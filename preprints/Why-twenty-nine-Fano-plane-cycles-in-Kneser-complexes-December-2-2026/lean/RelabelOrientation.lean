import SignedFaces
import Mathlib.Data.Finset.Image

namespace KneserIntegral.Relabel
open Finset SignedFaces
open scoped BigOperators
variable {A B : Type*} [LinearOrder A] [LinearOrder B]

def bit {T : Type*} [LinearOrder T] (i j : T) : ℤ := if j < i then -1 else 1

def cross (f : A→B) (i j : A) : ℤ :=
  if i < j ∧ f j < f i then -1 else 1

def orientation (f : A→B) (s : Finset A) : ℤ :=
  ∏ i∈s, ∏ j∈s, cross f i j

theorem cross_self (f : A→B) (i : A) : cross f i i=1 := by simp [cross]

theorem cross_pair (f : A→B) {i j : A} (h : f i≠f j) :
    cross f i j * cross f j i = bit i j * bit (f i) (f j) := by
  have hij : i≠j := fun hh => h (congrArg f hh)
  rcases lt_or_gt_of_ne hij with a|a <;>
  rcases lt_or_gt_of_ne h with b|b <;>
  simp [cross,bit,a,b,not_lt_of_ge a.le,not_lt_of_ge b.le]

theorem sign_bits {T : Type*} [LinearOrder T] (s : Finset T) (i : T) :
    sign s i = ∏ j∈s, bit i j := by
  simp [sign,rank,bit,←Finset.prod_filter]

theorem orientation_erase (f : A→B) (s : Finset A) {i : A} (hi : i∈s) :
    orientation f s = orientation f (s.erase i) *
      (∏ j∈s.erase i, cross f i j * cross f j i) := by
  unfold orientation
  rw [←prod_erase_mul s (fun a => ∏ b∈s, cross f a b) hi]
  have decomp (a : A) :
      (∏ b∈s, cross f a b) = (∏ b∈s.erase i, cross f a b) * cross f a i :=
    (prod_erase_mul s _ hi).symm
  simp only [decomp,prod_mul_distrib,cross_self,mul_one]
  ring

theorem sign_bits_erase {T : Type*} [LinearOrder T] (s : Finset T) {i : T} (hi : i∈s) :
    sign s i = ∏ j∈s.erase i, bit i j := by
  rw [sign_bits,←prod_erase_mul _ _ hi]
  simp [bit]

theorem image_erase (f : A→B) (s : Finset A) {i : A}
    (hi : i∈s) (inj : Set.InjOn f ↑s) : (s.erase i).image f = (s.image f).erase (f i) := by
  ext z
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have hjs := mem_of_mem_erase hj
    have hh : f j ≠ f i := fun e => (mem_erase.mp hj).1 (inj hjs hi e)
    exact mem_erase.mpr ⟨hh,mem_image_of_mem _ hjs⟩
  · intro h
    obtain ⟨hn,hm⟩ := mem_erase.mp h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨j,mem_erase.mpr ⟨fun e => hn (congrArg f e),hj⟩,rfl⟩

theorem transported_bit_prod (f : A→B) (s : Finset A) {i : A}
    (hi : i∈s) (inj : Set.InjOn f ↑s) :
    sign (s.image f) (f i) = ∏ j∈s.erase i, bit (f i) (f j) := by
  rw [sign_bits_erase _ (mem_image_of_mem _ hi),←image_erase f s hi inj]
  apply prod_image
  intro a ha b hb e
  exact inj (mem_of_mem_erase ha) (mem_of_mem_erase hb) e

theorem orientation_boundary (f : A→B) (s : Finset A) {i : A}
    (hi : i∈s) (inj : Set.InjOn f ↑s) :
    orientation f s * sign (s.image f) (f i) =
      orientation f (s.erase i) * sign s i := by
  rw [orientation_erase f s hi]
  have hfactor :
      (∏ j∈s.erase i, cross f i j*cross f j i) =
        sign s i * sign (s.image f) (f i) := by
    rw [sign_bits_erase _ hi,transported_bit_prod f s hi inj,←prod_mul_distrib]
    apply prod_congr rfl
    intro j hj
    apply cross_pair
    intro h
    exact (mem_erase.mp hj).1 ((inj hi (mem_of_mem_erase hj) h).symm)
  rw [hfactor]
  have sq : sign (s.image f) (f i) * sign (s.image f) (f i) = 1 := by
    unfold sign
    rw [←mul_pow]
    norm_num
  calc
    _ = orientation f (s.erase i) * sign s i *
        (sign (s.image f) (f i) * sign (s.image f) (f i)) := by ring
    _ = _ := by rw [sq,mul_one]

theorem orientation_unit (f : A→B) (s : Finset A) : IsUnit (orientation f s) := by
  unfold orientation
  apply Finset.prod_induction _ IsUnit (fun _ _ a b => a.mul b) isUnit_one
  intro i _
  apply Finset.prod_induction _ IsUnit (fun _ _ a b => a.mul b) isUnit_one
  intro j _
  unfold cross
  split
  · exact isUnit_one.neg
  · exact isUnit_one

#print axioms orientation_boundary
#print axioms orientation_unit
end KneserIntegral.Relabel
