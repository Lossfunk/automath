import SingleTerminal
import SingleMeaning
import SingleCount

noncomputable section
open scoped BigOperators
namespace ExactFull.Single
open SingleOrientation

def signBits (t : Choice) (a : Idx) : F2 := if t a=some false then 1 else 0
def fromBits (x : Idx → F2) : Choice := fun a => some (decide (x a=0))
def goodChoices := {t : Choice // good signed t}

theorem mod_two_zero (n : ℕ) : (n : F2) = 0 ↔ n%2=0 := by
  rw [ZMod.natCast_zmod_eq_zero_iff_dvd, Nat.dvd_iff_mod_eq_zero]

theorem count_bits (t : Choice) (a : Idx) :
    (forwardCount signed t a : F2) = row a (signBits t) := by
  unfold forwardCount row signBits
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : t (neigh a i) = some false <;> simp [hi,signed]

theorem bit_cases (x : F2) : x=0 ∨ x=1 := by
  have h := x.val_lt
  have hc : x.val=0 ∨ x.val=1 := by omega
  rw [← x.natCast_zmod_val]
  rcases hc with hc|hc <;> simp [hc]

theorem bits_roundtrip (x : Idx→F2) (a : Idx) :
    signBits (fromBits x) a = x a := by
  rcases bit_cases (x a) with h|h
  · simp [signBits,fromBits,h]
  · have h10 : (1:F2) ≠ 0 := by decide +kernel
    simp [signBits,fromBits,h,h10]

theorem choice_roundtrip (t : Choice) (h : ∀ a, t a ≠ none) (a : Idx) :
    fromBits (signBits t) a = t a := by
  cases ht : t a with
  | none => exact False.elim (h a ht)
  | some b =>
    have h10 : (1:F2) ≠ 0 := by decide +kernel
    cases b <;> simp [fromBits,signBits,ht,h10]

def classifyChoices : zeroParity ≃ goodChoices where
  toFun x := ⟨fromBits x.1,fun a => by simp [fromBits], fun a => by
    apply (mod_two_zero _).mp
    rw [count_bits]
    unfold row
    simp_rw [bits_roundtrip]
    exact x.2 a⟩
  invFun t := ⟨signBits t.1,fun a => by
    rw [← count_bits]
    exact (mod_two_zero _).mpr (t.2.2 a)⟩
  left_inv x := Subtype.ext (funext (bits_roundtrip x.1))
  right_inv t := Subtype.ext (funext (choice_roundtrip t.1 t.2.1))

instance : Fintype goodChoices := Fintype.ofEquiv zeroParity classifyChoices

theorem count_good_choices : Fintype.card goodChoices = 32768 := by
  rw [← Fintype.card_congr classifyChoices,orientation_count]

theorem family_injective : Function.Injective family := by
  intro x y h
  funext a
  cases hx : x a with
  | some d => exact ((mem_family y a d).mp (h ▸ (mem_family x a d).mpr hx)).symm
  | none =>
    cases hy : y a with
    | none => rfl
    | some d =>
      have he := (mem_family x a d).mp (h.symm ▸ (mem_family y a d).mpr hy)
      rw [hx] at he
      contradiction

/-- The group is nontrivial precisely on the two-graph choices. -/
theorem nontrivial_iff (t : Choice) :
    Nontrivial (ExactFull.selectedH4 ExactFull.allChecks (family t) (family_valid t)) ↔
      good signed t := by
  constructor
  · intro hc
    by_contra hh
    exact (not_nontrivial_iff_subsingleton.mpr (actual_trivial t hh)) hc
  · intro h
    let e := actual_cyclic t h
    exact e.symm.injective.nontrivial

/-- Flipping a triangle toggles at least one four-set parity. -/
theorem flipped_row (a : Idx) :
    row (neigh a 0) (del a) = 1 := by
  have c : ∀ j ∈ List.range 35,
      (let b : Idx := ⟨j%35,by omega⟩; row (neigh b 0) (del b)=1) :=
    TriangleLocal.all_check (by decide +kernel)
  simpa only [Nat.mod_eq_of_lt a.isLt] using c a.val (List.mem_range.mpr a.isLt)

def flipBit (x : Idx → F2) (a : Idx) : Idx → F2 := fun b => x b + del a b

theorem flip_kills (x : zeroParity) (a : Idx) :
    ¬ good signed (fromBits (flipBit x.1 a)) := by
  intro h
  have hh := (classifyChoices.symm ⟨fromBits (flipBit x.1 a),h⟩).2 (neigh a 0)
  change row (neigh a 0) (signBits (fromBits (flipBit x.1 a))) = 0 at hh
  simp_rw [row,bits_roundtrip,flipBit,Finset.sum_add_distrib] at hh
  change row (neigh a 0) x.1 + row (neigh a 0) (del a) = 0 at hh
  rw [x.2,flipped_row,zero_add] at hh
  exact (by decide +kernel : (1 : F2) ≠ 0) hh

end ExactFull.Single
#print axioms ExactFull.Single.nontrivial_iff
#print axioms ExactFull.Single.count_good_choices
#print axioms ExactFull.Single.family_injective
#print axioms ExactFull.Single.flip_kills
