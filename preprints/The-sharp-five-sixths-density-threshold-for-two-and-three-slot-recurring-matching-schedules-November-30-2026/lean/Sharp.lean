import Fractional
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Basic

namespace PolyDensity23
open PolyPhase
open scoped BigOperators
noncomputable section
open Classical

abbrev Cycle (s : ℕ) := ZMod (2*s+1)

variable (s : ℕ)
def oddPos (a : Cycle s) : Prop := a.val % 2 = 1

def nextVertex (e : Cycle s) : Cycle s := e + 1

lemma pos_val (x : Cycle s) : x.val < 2*s+1 := ZMod.val_lt x

lemma val_cast_small {n : ℕ} (hn : n < 2*s+1) :
    (n : Cycle s).val = n := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn]

lemma no_neighbor_odds (a : Cycle s) (ha : oddPos s a) :
    ¬ oddPos s (a+1) := by
  have hbound := pos_val s a
  unfold oddPos at *
  have ht : a.val+1 < 2*s+1 := by omega
  have hc : a+1 = ((a.val+1 : ℕ) : Cycle s) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    simp
  rw [hc, val_cast_small s ht]
  omega

lemma touches_cases {a b : Cycle s}
    (h : touches id (nextVertex s) a b) : b = a+1 ∨ a = b+1 := by
  rcases h with ⟨hne,v,hva,hvb⟩
  change (a = v ∨ a+1 = v) at hva
  change (b = v ∨ b+1 = v) at hvb
  rcases hva with h1|h1 <;> rcases hvb with h2|h2
  · exact False.elim (hne (h1.trans h2.symm))
  · exact Or.inr (h1.trans h2.symm)
  · exact Or.inl (h2.trans h1.symm)
  · exact False.elim (hne (add_right_cancel (h1.trans h2.symm)))

lemma rotated_match (r : Cycle s) {a b : Cycle s}
    (h : touches id (nextVertex s) a b) :
    ¬ (oddPos s (a-r) ∧ oddPos s (b-r)) := by
  intro ⟨ha,hb⟩
  rcases touches_cases s h with h'|h'
  · have he : b-r = (a-r)+1 := by rw [h']; abel
    exact no_neighbor_odds s (a-r) ha (he ▸ hb)
  · have he : a-r = (b-r)+1 := by rw [h']; abel
    exact no_neighbor_odds s (b-r) hb (he ▸ ha)

def oddEquiv : Fin s ≃ {a : Cycle s // oddPos s a} where
  toFun i := ⟨((2*i.val+1 : ℕ) : Cycle s), by
    unfold oddPos
    rw [val_cast_small s (by omega)]
    omega⟩
  invFun a := ⟨a.val.val / 2, by
    have hh := pos_val s a.val
    have hp := a.property
    unfold oddPos at hp
    omega⟩
  left_inv i := by
    apply Fin.ext
    change ((((2*i.val+1 : ℕ) : Cycle s)).val / 2) = i.val
    rw [val_cast_small s (by omega)]
    omega
  right_inv a := by
    apply Subtype.ext
    change (((2*(a.val.val / 2)+1 : ℕ) : Cycle s)) = a.val
    have ha := a.property
    unfold oddPos at ha
    have he : 2*(a.val.val/2)+1 = a.val.val := by omega
    rw [he, ZMod.natCast_zmod_val]

lemma count_odd : (Finset.univ.filter (oddPos s)).card = s := by
  rw [← Fintype.card_of_subtype (Finset.univ.filter (oddPos s)) (p := oddPos s) (by simp),
    ← Fintype.card_congr (oddEquiv s), Fintype.card_fin]

lemma rotated_sum (e : Cycle s) (q : ℚ) :
    (∑ a : Cycle s, if oddPos s (e-a) then q else 0) = (s:ℚ)*q := by
  let f : Cycle s ≃ Cycle s := {
    toFun := fun a => e-a
    invFun := fun a => e-a
    left_inv := fun a => by exact sub_sub_cancel e a
    right_inv := fun a => by exact sub_sub_cancel e a }
  calc
    _ = (∑ a : Cycle s, if oddPos s a then q else 0) :=
      Equiv.sum_comp f (fun b => if oddPos s b then q else 0)
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [count_odd, nsmul_eq_mul]

def rotationsBudget (hs : 0 < s) :
    Budget (id : Cycle s → Cycle s) (nextVertex s) (oddPos s) (Option (Cycle s)) where
  w i := match i with
    | none => 1/6
    | some _ => 1/(3*(s:ℚ))
  nz i := by
    have hq : (0:ℚ) < s := by exact_mod_cast hs
    cases i
    · norm_num
    · change (0:ℚ) ≤ 1/(3*(s:ℚ))
      positivity
  on i e := match i with
    | none => oddPos s e
    | some a => oddPos s (e-a)
  mtch i a b h := by
    cases i with
    | none => simpa using rotated_match s 0 h
    | some a => exact rotated_match s a h
  covers e := by
    have hq : (0:ℚ) < s := by exact_mod_cast hs
    rw [Fintype.sum_option]
    change demand (oddPos s e) ≤ (if oddPos s e then 1/6 else 0) +
      ∑ a : Cycle s, if oddPos s (e-a) then 1/(3*(s:ℚ)) else 0
    rw [rotated_sum]
    have hc : (s:ℚ) * (1 / (3 * (s:ℚ))) = 1/3 := by
      field_simp
      ring
    rw [hc]
    by_cases h : oddPos s e <;> norm_num [demand,h]

lemma rotations_total (hs : 0 < s) :
    (∑ i : Option (Cycle s), (rotationsBudget s hs).w i) = 5/6 + 1/(3*(s:ℚ)) := by
  have hq : (0:ℚ) < s := by exact_mod_cast hs
  rw [Fintype.sum_option]
  change 1/6 + (∑ _ : Cycle s, 1/(3*(s:ℚ))) = _
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  field_simp
  ring

def lg (i : ℕ) : Cycle s := ((2*i : ℕ) : Cycle s)
def sh (i : ℕ) : Cycle s := ((2*i+1 : ℕ) : Cycle s)

lemma lg_deadline {i : ℕ} (hi : i ≤ s) : ¬ oddPos s (lg s i) := by
  unfold lg oddPos
  rw [val_cast_small s (by omega)]
  omega

lemma sh_deadline {i : ℕ} (hi : i < s) : oddPos s (sh s i) := by
  unfold sh oddPos
  rw [val_cast_small s (by omega)]
  omega

lemma addOne_touches {a b : Cycle s} (h : b = a+1) (hne : a ≠ b) :
    touches id (nextVertex s) a b :=
  ⟨hne,b,Or.inr h.symm,Or.inl rfl⟩

lemma touches_symm {a b : Cycle s} : touches id (nextVertex s) a b →
    touches id (nextVertex s) b a := by
  rintro ⟨hne,v,h1,h2⟩
  exact ⟨hne.symm,v,h2,h1⟩

lemma adjacent_ne {a : Cycle s} (hs : 0 < s) : a ≠ a+1 := by
  intro h
  have hh : (0:Cycle s) = 1 := add_left_cancel (a := a) (by simpa using h)
  have hv := congrArg ZMod.val hh
  change ((0:ℕ) : Cycle s).val = ((1:ℕ) : Cycle s).val at hv
  rw [val_cast_small s (by omega),val_cast_small s (by omega)] at hv
  contradiction

lemma closing (hs : 0 < s) : touches id (nextVertex s) (lg s 0) (lg s s) := by
  have h' : lg s 0 = lg s s+1 := by
    unfold lg
    rw [Nat.cast_zero]
    calc
      _ = ((2*s+1 : ℕ) : Cycle s) := (ZMod.natCast_self (2*s+1)).symm
      _ = _ := by simp only [Nat.cast_add,Nat.cast_one]
  exact touches_symm s (addOne_touches s h' (by
    rw [h']; exact adjacent_ne s hs))

/-- No infinite matching calendar on the alternating odd cycle. -/
theorem rotation_cycle_infeasible (hs : 0 < s)
    (X : Cycle s → ℕ → Prop) (hM : ∀ e, Meets (if oddPos s e then 2 else 3) (X e))
    (hD : ∀ a b, touches id (nextVertex s) a b → Apart (X a) (X b)) : False := by
  apply alternating_odd_cycle_obstruction (s := s) (fun i => X (sh s i)) (fun i => X (lg s i))
  · intro i hi
    simpa [sh_deadline s hi] using hM (sh s i)
  · intro i hi
    simpa [lg_deadline s hi] using hM (lg s i)
  · intro i _
    have he : sh s i = lg s i+1 := by simp [sh,lg,Nat.cast_add]
    exact hD _ _ (touches_symm s (addOne_touches s he (by
      rw [he]; exact adjacent_ne s hs)))
  · intro i _
    have he : lg s (i+1) = sh s i+1 := by
      norm_num [sh,lg,Nat.mul_add, Nat.cast_add]
      ring
    exact hD _ _ (addOne_touches s he (by rw [he]; exact adjacent_ne s hs))
  · exact hD _ _ (closing s hs)

/-- No matching of the odd cycle uses more than s edges. -/
lemma match_size (hs : 0 < s) (p : Cycle s → Prop)
    (disj : ∀ a b, touches id (nextVertex s) a b → ¬ (p a ∧ p b)) :
    (Finset.univ.filter p).card ≤ s := by
  let T := Finset.univ.filter p
  let U := T.image (fun a => a+1)
  have hU : U.card = T.card := Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)
  have htu : Disjoint T U := by
    apply Finset.disjoint_left.mpr
    intro e he hUe
    obtain ⟨a,ha,h⟩ := Finset.mem_image.mp hUe
    have he' := (Finset.mem_filter.mp he).2
    have ha' := (Finset.mem_filter.mp ha).2
    exact disj a e (addOne_touches s h.symm (by rw [←h]; exact adjacent_ne s hs)) ⟨ha',he'⟩
  have hu := Finset.card_le_card (Finset.subset_univ (T ∪ U))
  rw [Finset.card_union_of_disjoint htu, hU, Finset.card_univ, ZMod.card] at hu
  change T.card ≤ s
  omega

/-- Every fractional budget on this odd cycle pays at least the
cost of rotationsBudget; thus its poly density is known exactly. -/
theorem rotations_optimal {I : Type*} [Fintype I] (hs : 0 < s)
    (B : Budget (id : Cycle s → Cycle s) (nextVertex s) (oddPos s) I) :
    5/6 + 1/(3*(s:ℚ)) ≤ ∑ i, B.w i := by
  have ht : (∑ e : Cycle s, demand (oddPos s e)) ≤ ∑ i, ∑ e : Cycle s, B.mass i e := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun e _ => B.covers e)
  have ha (i : I) : (∑ e : Cycle s, B.mass i e) ≤ (s:ℚ) * B.w i := by
    simp only [Budget.mass, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast match_size s hs _ (B.mtch i)) (B.nz i)
  have hb : (∑ i, ∑ e : Cycle s, B.mass i e) ≤ (s:ℚ) * ∑ i, B.w i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => ha i)
  have he (e : Cycle s) : demand (oddPos s e) = (if oddPos s e then (1:ℚ)/6 else 0) + 1/3 := by
    by_cases h : oddPos s e <;> norm_num [demand,h]
  have ut := ht.trans hb
  simp only [he, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    count_odd, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at ut
  have hq : (0:ℚ) < s := by exact_mod_cast hs
  have hcancel : 5/6 + 1/(3*(s:ℚ)) = ((s:ℚ)*(1/6) + (2*(s:ℚ)+1)*(1/3))/s := by
    field_simp
    ring
  rw [hcancel, div_le_iff₀ hq, mul_comm (∑ i, B.w i)]
  exact ut

#print axioms rotations_optimal

/-- For any rational cap above 5/6 there is an infeasible instance
with a certificate strictly below that cap. -/
theorem counterexample_below (d : ℚ) (hd : (5:ℚ)/6 < d) :
    ∃ s : ℕ, ∃ hs : 0 < s,
      (∑ i : Option (Cycle s), (rotationsBudget s hs).w i) < d ∧
      ¬ (∃ X : Cycle s → ℕ → Prop,
        (∀ e, Meets (if oddPos s e then 2 else 3) (X e)) ∧
        (∀ a b, touches id (nextVertex s) a b → Apart (X a) (X b))) := by
  have hdelta : 0 < d-(5:ℚ)/6 := sub_pos.mpr hd
  obtain ⟨s, hs⟩ := exists_nat_gt (1/(d-(5:ℚ)/6))
  have hspos : (0:ℚ) < s := (by positivity : 0 < 1/(d-(5:ℚ)/6)).trans hs
  have hN : 0 < s := by exact_mod_cast hspos
  refine ⟨s,hN,?_ ,?_⟩
  · rw [rotations_total]
    have h1 : 1 < (s:ℚ)*(d-5/6) := (div_lt_iff₀ hdelta).mp hs
    have h2 : (1:ℚ)/(3*(s:ℚ)) < d-5/6 := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  · rintro ⟨X,hM,hD⟩
    exact rotation_cycle_infeasible s hN X hM hD

#print axioms counterexample_below
#print axioms rotations_total
#print axioms rotation_cycle_infeasible
end
end PolyDensity23
