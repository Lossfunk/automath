import SignedFaces
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

namespace KneserIntegral.CubeCycle
open Finset SignedFaces
open scoped BigOperators
variable (n : ℕ)

abbrev Alphabet (n : ℕ) := Fin n ×ₗ Bool
local instance (priority := 2000) (n : ℕ) : DecidableEq (Alphabet n) := LinearOrder.toDecidableEq
abbrev Choice (n : ℕ) := Fin n → Bool

def tag (b : Choice n) (i : Fin n) : Alphabet n := toLex (i,b i)
def facet (b : Choice n) : Finset (Alphabet n) := univ.image (tag n b)

theorem tag_inj (b : Choice n) : Function.Injective (tag n b) := by
  intro a c he
  exact congrArg (fun z : Alphabet n => (ofLex z).1) he

theorem tag_lt (b : Choice n) (i j : Fin n) : tag n b i < tag n b j ↔ i<j := by
  rw [tag,tag,Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h|⟨he,hh⟩)
    · exact h
    · change i = j at he
      subst j
      exact False.elim ((lt_irrefl _) hh)
  · exact Or.inl

theorem tag_rank (b : Choice n) (i : Fin n) :
    rank (facet n b) (tag n b i) = (univ.filter (fun j : Fin n => j < i)).card := by
  have eq : (facet n b).filter (fun a => a < tag n b i) =
      (univ.filter (fun j : Fin n => j < i)).image (tag n b) := by
    ext a
    constructor
    · intro h
      obtain ⟨ha,lt⟩ := mem_filter.mp h
      obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(tag_lt n b j i).mp lt⟩,rfl⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_image.mpr ⟨j,mem_univ _,rfl⟩,(tag_lt n b j i).mpr (mem_filter.mp hj).2⟩
  rw [rank,eq,card_image_of_injective _ (tag_inj n b)]

def drop (b : Choice n) (i : Fin n) : Finset (Alphabet n) :=
  (univ.erase i).image (tag n b)

theorem erase_tag (b : Choice n) (i : Fin n) : (facet n b).erase (tag n b i)=drop n b i := by
  ext a
  constructor
  · intro h
    obtain ⟨hne,hm⟩ := mem_erase.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨j,mem_erase.mpr ⟨fun he => hne (congrArg (tag n b) he),mem_univ _⟩,rfl⟩
  · rintro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mem_erase.mpr ⟨fun he => (mem_erase.mp hj).1 (tag_inj n b he),
      mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩

def flip (i : Fin n) (b : Choice n) : Choice n := Function.update b i (!b i)
theorem flip_self (b : Choice n) (i : Fin n) : flip n i b i = !b i := by simp [flip]
theorem flip_other (b : Choice n) {i j : Fin n} (h : j≠i) : flip n i b j=b j :=
  Function.update_of_ne h _ _
theorem flip_twice (b : Choice n) (i : Fin n) : flip n i (flip n i b)=b := by
  funext j
  by_cases h : j=i
  · subst j; simp [flip_self]
  · rw [flip_other n _ h,flip_other n _ h]

def flipPerm (i : Fin n) : Equiv.Perm (Choice n) :=
  ⟨flip n i,flip n i,fun b => flip_twice n b i,fun b => flip_twice n b i⟩

theorem drop_flip (b : Choice n) (i : Fin n) : drop n (flip n i b) i=drop n b i := by
  unfold drop
  apply image_congr
  intro j hj
  simp only [tag,flip_other n b (mem_erase.mp hj).1]

def weight (b : Choice n) : ℤ := ∏ i, if b i then -1 else 1

theorem weight_flip (b : Choice n) (i : Fin n) : weight n (flip n i b) = -weight n b := by
  unfold weight
  rw [←prod_erase_mul _ _ (mem_univ i),←prod_erase_mul _ _ (mem_univ i)]
  have eq :
      (∏ j∈univ.erase i, if flip n i b j then (-1:ℤ) else 1) =
        ∏ j∈univ.erase i, if b j then (-1:ℤ) else 1 := by
    apply prod_congr rfl
    intro j hj
    rw [flip_other n _ (mem_erase.mp hj).1]
  rw [eq,flip_self]
  cases b i <;> simp

theorem weight_unit (b : Choice n) : IsUnit (weight n b) := by
  apply Finset.prod_induction _ IsUnit (fun _ _ h k => h.mul k) isUnit_one
  intro i _
  split
  · exact isUnit_one.neg
  · exact isUnit_one

theorem coeff_split (a : Finset (Alphabet n)) (b : Choice n) :
    coeff a (facet n b) =
      ∑ i : Fin n, if a=drop n b i then (-1:ℤ)^((univ.filter (fun j : Fin n => j < i)).card) else 0 := by
  unfold coeff facet
  rw [sum_image (fun _ _ _ _ h => tag_inj n b h)]
  apply sum_congr rfl
  intro i _
  change (if a=(facet n b).erase (tag n b i) then sign (facet n b) (tag n b i) else 0)=_
  rw [erase_tag,sign,tag_rank]

theorem integral_cycle (a : Finset (Alphabet n)) :
    ∑ b : Choice n, weight n b * coeff a (facet n b) = 0 := by
  classical
  simp only [coeff_split,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  let g := fun b : Choice n =>
    weight n b * (if a=drop n b i then (-1:ℤ)^((univ.filter (fun j : Fin n => j < i)).card) else 0)
  have flipneg (b : Choice n) : g ((flipPerm n i) b) = -g b := by
    change weight n (flip n i b) * (if a=drop n (flip n i b) i then (-1:ℤ)^((univ.filter (fun j : Fin n => j < i)).card) else 0) = _
    rw [weight_flip,drop_flip,neg_mul]
  have eq := Equiv.sum_comp (flipPerm n i) g
  have e : (∑ b, (-g b)) = ∑ b, g b := by simpa only [Function.comp_apply,flipneg] using eq
  rw [sum_neg_distrib] at e
  change (∑ b, g b)=0
  omega

#print axioms integral_cycle
#print axioms weight_unit
end KneserIntegral.CubeCycle
