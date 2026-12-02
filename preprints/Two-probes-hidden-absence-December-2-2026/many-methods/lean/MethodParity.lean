import MethodWitness
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fintype.Sum

namespace HiddenAtom.Many
open scoped BigOperators
noncomputable section

abbrev OddMethods (h : ℕ) := Fin h ⊕ (Unit ⊕ Fin h)
abbrev EvenMethods (h : ℕ) := (Unit ⊕ Fin h) ⊕ (Unit ⊕ Fin h)

def oddCount (h : ℕ) : ℝ := 2*(h:ℝ)+1
def evenCount (h : ℕ) : ℝ := 2*((h:ℝ)+1)

def oddLo (h : ℕ) (e : ℝ) : OddMethods h→ℝ :=
  Sum.elim (fun _ => 1/2) (Sum.elim (fun _ => (1+e)/2) (fun _ => 1/2))
def oddHi (h : ℕ) (e : ℝ) : OddMethods h→ℝ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => (1+e)/2) (fun _ => 0))
def evenLo (h : ℕ) (e : ℝ) : EvenMethods h→ℝ :=
  Sum.elim (fun _ => 1/2) (Sum.elim (fun _ => (1+e)/2) (fun _ => 1/2))
def evenHi (h : ℕ) (e : ℝ) : EvenMethods h→ℝ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => e/2) (fun _ => 0))

theorem card_odd (h : ℕ) : count (I:=OddMethods h)=oddCount h := by
  simp [count,oddCount,Fintype.card_sum]
  ring

theorem card_even (h : ℕ) : count (I:=EvenMethods h)=evenCount h := by
  simp [count,evenCount,Fintype.card_sum]
  ring

theorem oddLo_dom (h : ℕ) (e : ℝ) (he : 0<e) (he1 : e≤1) : domain e (oddLo h e) := by
  constructor
  · rintro (a|(u|b))
    all_goals simp only [oddLo,Sum.elim_inl,Sum.elim_inr]; constructor <;> linarith
  · exact Or.inr ⟨.inr (.inl ()),by change e≤(1+e)/2; linarith⟩

theorem oddHi_dom (h : ℕ) (e : ℝ) (he : 0<e) (he1 : e≤1) : domain e (oddHi h e) := by
  constructor
  · rintro (a|(u|b))
    all_goals simp only [oddHi,Sum.elim_inl,Sum.elim_inr]; constructor <;> linarith
  · exact Or.inr ⟨.inr (.inl ()),by change e≤(1+e)/2; linarith⟩

theorem evenLo_dom (h : ℕ) (e : ℝ) (he : 0<e) (he1 : e≤1) : domain e (evenLo h e) := by
  constructor
  · rintro (a|(u|b))
    all_goals simp only [evenLo,Sum.elim_inl,Sum.elim_inr]; constructor <;> linarith
  · exact Or.inr ⟨.inr (.inl ()),by change e≤(1+e)/2; linarith⟩

theorem evenHi_dom (h : ℕ) (e : ℝ) (he : 0<e) (he1 : e≤1) : domain e (evenHi h e) := by
  constructor
  · rintro (a|(u|b))
    all_goals simp only [evenHi,Sum.elim_inl,Sum.elim_inr]; constructor <;> linarith
  · exact Or.inr ⟨.inl (.inl ()),he1⟩

theorem odd_subtotal (h : ℕ) (e : ℝ) :
    subtotal (oddLo h e)=middle (oddCount h) e ∧
      subtotal (oddHi h e)=middle (oddCount h) e := by
  constructor <;> simp [subtotal,oddLo,oddHi,middle,oddCount,Fintype.sum_sum_type] <;> ring

theorem even_subtotal (h : ℕ) (e : ℝ) :
    subtotal (evenLo h e)=middle (evenCount h) e ∧
      subtotal (evenHi h e)=middle (evenCount h) e := by
  constructor <;> simp [subtotal,evenLo,evenHi,middle,evenCount,Fintype.sum_sum_type] <;> ring

theorem odd_square (h : ℕ) (e : ℝ) :
    (1-e)*squares (oddLo h e)+e*squares (oddHi h e)=middle (oddCount h) e*((1+e)/2) := by
  simp [squares,oddLo,oddHi,middle,oddCount,Fintype.sum_sum_type]
  ring

theorem even_square (h : ℕ) (e θ : ℝ)
    (relation : θ*(evenCount h-2*e)=(evenCount h-1)*e) :
    (1-θ)*squares (evenLo h e)+θ*squares (evenHi h e)=middle (evenCount h) e*((1+e)/2) := by
  unfold evenCount at relation
  simp [squares,evenLo,evenHi,middle,evenCount,Fintype.sum_sum_type]
  linear_combination relation / 4

def Sharp (I : Type) [Fintype I] [DecidableEq I] (e d : ℝ) : Prop :=
  (∀ {L : Type} [Fintype L] (m n : L→ℝ) (x : L→I→ℝ), prob m → prob n →
    (∀ j, domain e (x j)) → sameLaw m n x →
    |expectation m (fun j => absent (x j))-expectation n (fun j => absent (x j))|≤d) ∧
  (∃ m n : (Fin 5 × Equiv.Perm I)→ℝ, ∃ x : (Fin 5 × Equiv.Perm I)→I→ℝ,
    prob m ∧ prob n ∧ (∀ j, domain e (x j)) ∧ sameLaw m n x ∧
    expectation m (fun j => absent (x j))-
      expectation n (fun j => absent (x j))=d)

theorem odd_sharp (h : ℕ) (e : ℝ) (he : 0<e) (he1 : e≤1) :
    Sharp (OddMethods h) e (limitWidth (oddCount h) e) := by
  have hc : 1≤oddCount h := by
    unfold oddCount
    have : 0≤(h:ℝ) := Nat.cast_nonneg h
    linarith
  constructor
  · intro L _ m n x hm hn dh hl
    have heK := (he1.trans hc).trans (card_odd h).symm.le
    simpa [card_odd,limitWidth] using all_method_upper e he heK m n x hm hn dh hl
  · exact midpoint_attains e e he he1 (.inr (.inl ())) (oddCount h) (card_odd h).symm
      (zero_lt_one.trans_le hc) ⟨he.le,he1⟩ (oddLo h e) (oddHi h e)
      (oddLo_dom h e he he1) (oddHi_dom h e he he1) (odd_subtotal h e).1 (odd_subtotal h e).2
      (odd_square h e)

theorem even_low_sharp (h : ℕ) (e : ℝ) (he : 0<e) (he1 : e≤1)
    (small : e≤evenCount h/(evenCount h+1)) :
    Sharp (EvenMethods h) e (limitWidth (evenCount h) e) := by
  let K := evenCount h
  have hc : 2≤K := by
    dsimp [K,evenCount]
    have : 0≤(h:ℝ) := Nat.cast_nonneg h
    linarith
  have hK : 0<K := by linarith
  have eK : e*(K+1)≤K := (le_div_iff₀ (by linarith)).mp small
  have denom : 0<K-2*e := by
    have eq : K-2*e = (K-2)+2*(1-e) := by ring
    have : e<1 := by
      by_contra! nh
      have eq : e=1 := le_antisymm he1 nh
      rw [eq] at eK
      linarith
    linarith
  let θ := (K-1)*e/(K-2*e)
  have θ_good : θ∈Set.Icc 0 1 := by
    constructor
    · exact div_nonneg (mul_nonneg (by linarith) he.le) denom.le
    · apply (div_le_iff₀ denom).mpr
      nlinarith [eK]
  have rel : θ*(K-2*e)=(K-1)*e := div_mul_cancel₀ _ denom.ne'
  constructor
  · intro L _ m n x hm hn dh hl
    have heK : e≤count (I:=EvenMethods h) := by rw [card_even]; linarith
    simpa [card_even,limitWidth] using all_method_upper e he heK m n x hm hn dh hl
  · exact midpoint_attains e θ he he1 (.inr (.inl ())) K (card_even h).symm
      hK θ_good (evenLo h e) (evenHi h e) (evenLo_dom h e he he1) (evenHi_dom h e he he1)
      (even_subtotal h e).1 (even_subtotal h e).2 (even_square h e θ rel)

#print axioms odd_sharp
#print axioms even_low_sharp
end
end HiddenAtom.Many
