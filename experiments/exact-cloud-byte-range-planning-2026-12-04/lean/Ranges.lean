import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace Ranges
abbrev Prefix := Nat → Int

def Sat (S : Set (Nat × Nat × Int × Int)) (P : Prefix) : Prop :=
  ∀ i j l u, (i,j,l,u) ∈ S → l ≤ P j - P i ∧ P j - P i ≤ u

def fl (d t : Int) (A B : Prefix) (i : Nat) : Int :=
  ((d-t)*A i+t*B i) / d

def ce (d t : Int) (A B : Prefix) (i : Nat) : Int :=
  -((-((d-t)*A i+t*B i)) / d)

theorem fl_bound {S} {d t : Int} (dp : 0 < d) (tl : 0 ≤ t) (tu : t ≤ d)
    {A B : Prefix} (a : Sat S A) (b : Sat S B) : Sat S (fl d t A B) := by
  intro i j l u h
  have ha := a i j l u h
  have hb := b i j l u h
  let xi := (d-t)*A i+t*B i
  let xj := (d-t)*A j+t*B j
  have dlo : xi+d*l ≤ xj := by
    dsimp [xi,xj]
    nlinarith only [mul_nonneg (sub_nonneg.mpr tu) (sub_nonneg.mpr ha.1),
      mul_nonneg tl (sub_nonneg.mpr hb.1)]
  have dhi : xj ≤ xi+d*u := by
    dsimp [xi,xj]
    nlinarith only [mul_nonneg (sub_nonneg.mpr tu) (sub_nonneg.mpr ha.2),
      mul_nonneg tl (sub_nonneg.mpr hb.2)]
  have l1 := Int.ediv_le_ediv dp dlo
  have l2 := Int.ediv_le_ediv dp dhi
  rw [Int.add_mul_ediv_left _ _ dp.ne'] at l1 l2
  change l ≤ xj/d-xi/d ∧ xj/d-xi/d ≤ u
  omega

theorem ce_bound {S} {d t : Int} (dp : 0 < d) (tl : 0 ≤ t) (tu : t ≤ d)
    {A B : Prefix} (a : Sat S A) (b : Sat S B) : Sat S (ce d t A B) := by
  intro i j l u h
  have ha := a i j l u h
  have hb := b i j l u h
  let xi := -((d-t)*A i+t*B i)
  let xj := -((d-t)*A j+t*B j)
  have dlo : xi+d*(-u) ≤ xj := by
    dsimp [xi,xj]
    nlinarith only [mul_nonneg (sub_nonneg.mpr tu) (sub_nonneg.mpr ha.2),
      mul_nonneg tl (sub_nonneg.mpr hb.2)]
  have dhi : xj ≤ xi+d*(-l) := by
    dsimp [xi,xj]
    nlinarith only [mul_nonneg (sub_nonneg.mpr tu) (sub_nonneg.mpr ha.1),
      mul_nonneg tl (sub_nonneg.mpr hb.1)]
  have l1 := Int.ediv_le_ediv dp dlo
  have l2 := Int.ediv_le_ediv dp dhi
  rw [Int.add_mul_ediv_left _ _ dp.ne'] at l1 l2
  change l ≤ -(xj/d) - (-(xi/d)) ∧ -(xj/d) - (-(xi/d)) ≤ u
  omega

theorem complementary {d t : Int} (dp : 0 < d) (A B : Prefix) (i : Nat) :
    fl d t A B i + ce d (d-t) A B i = A i + B i := by
  unfold fl ce
  have h : -((d-(d-t))*A i+(d-t)*B i) =
      ((d-t)*A i+t*B i)+d*(-(A i+B i)) := by ring
  rw [h, Int.add_mul_ediv_left _ _ dp.ne']
  ring

def cost (n : Nat) (w : Nat → Int) (P : Prefix) : Int :=
  ∑ i ∈ Finset.range n, w i * (P (i+1) - P i)

theorem cost_add (n : Nat) (w : Nat → Int) {A B C D : Prefix}
    (h : ∀ i, C i + D i = A i + B i) :
    cost n w C + cost n w D = cost n w A + cost n w B := by
  unfold cost
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hstep : (C (i+1)-C i)+(D (i+1)-D i) =
       (A (i+1)-A i)+(B (i+1)-B i) := by linarith [h i,h (i+1)]
  rw [← mul_add, ← mul_add, hstep]

/-- Two scalar-optimal plans with different counts can be blended in one
    prefix scan to hit any intermediate integer count without losing optimality. -/
theorem exact_count (S : Set (Nat × Nat × Int × Int)) (w : Nat → Int) (n : Nat)
    (A B : Prefix) (c : Int) (a : Sat S A) (b : Sat S B)
    (a0 : A 0 = 0) (b0 : B 0 = 0) (diff : A n < B n)
    (lo : A n ≤ c) (hi : c ≤ B n)
    (o : Int) (oa : cost n w A = o) (ob : cost n w B = o)
    (opt : ∀ P : Prefix, P 0 = 0 → Sat S P → o ≤ cost n w P) :
    ∃ C : Prefix, C 0 = 0 ∧ Sat S C ∧ C n = c ∧ cost n w C = o := by
  let d := B n-A n
  let t := c-A n
  have dp : 0 < d := sub_pos.mpr diff
  have tl : 0 ≤ t := sub_nonneg.mpr lo
  have tu : t ≤ d := sub_le_sub_right hi _
  let C := fl d t A B
  let D := ce d (d-t) A B
  have hc : Sat S C := fl_bound dp tl tu a b
  have hd : Sat S D := ce_bound dp (by linarith) (by linarith) a b
  have c0 : C 0 = 0 := by simp [C, fl, a0, b0]
  have d0 : D 0 = 0 := by simp [D, ce, a0, b0]
  have cn : C n = c := by
    have e1 : (d-t)*A n+t*B n = d*c := by dsimp [d,t]; ring
    simp only [C, fl, e1]
    exact Int.mul_ediv_cancel_left _ dp.ne'
  have w2 := cost_add n w (complementary dp A B (t := t))
  rw [oa, ob] at w2
  refine ⟨C,c0,hc,cn,?_⟩
  have x := opt C c0 hc
  have y := opt D d0 hd
  change cost n w C + cost n w D = o + o at w2
  linarith


/-- The finite byte optimum as a function of the request count is discretely convex.
    The client supplies that the three entries really are minima at their counts. -/
theorem midpoint_value (S : Set (Nat × Nat × Int × Int)) (w : Nat → Int)
    (n : Nat) (A B : Prefix) (c : Int) (a : Sat S A) (b : Sat S B)
    (a0 : A 0 = 0) (b0 : B 0 = 0) (ac : A n = c-1) (bc : B n = c+1)
    (m : Int) (opt : ∀ P : Prefix, P 0 = 0 → Sat S P → P n = c → m ≤ cost n w P) :
    2*m ≤ cost n w A + cost n w B := by
  let C := fl 2 1 A B
  let D := ce 2 (2-1) A B
  have hc : Sat S C := fl_bound (by decide) (by decide) (by decide) a b
  have hd : Sat S D := ce_bound (by decide) (by decide) (by decide) a b
  have c0 : C 0 = 0 := by simp [C, fl, a0, b0]
  have d0 : D 0 = 0 := by simp [D, ce, a0, b0]
  have cn : C n = c := by
    have h : (2-1)*A n+1*B n = 2*c := by rw [ac,bc];ring
    simp only [C,fl,h]
    exact Int.mul_ediv_cancel_left _ (by decide)
  have csum := complementary (by decide : 0 < (2:Int)) A B (t:=1) n
  have dn : D n = c := by
    change C n + D n = A n + B n at csum
    omega
  have w2 := cost_add n w (complementary (by decide : 0 < (2:Int)) A B (t:=1))
  change cost n w C + cost n w D = _ at w2
  linarith [opt C c0 hc cn, opt D d0 hd dn]

theorem supporting_step (f : Nat → Int) (l h k : Nat) (p : Int)
    (lk : l ≤ k) (kh : k ≤ h)
    (conv : ∀ i, l ≤ i → i+2 ≤ h → 2*f (i+1) ≤ f i+f (i+2))
    (neg : l < k → f k+p*↑k ≤ f (k-1)+p*↑(k-1))
    (pos : k < h → f k+p*↑k ≤ f (k+1)+p*↑(k+1)) :
    ∀ j, l ≤ j → j ≤ h → f k+p*↑k ≤ f j+p*↑j := by
  let g := fun i : Nat => f i+p*↑i
  have cv (i : Nat) (li : l ≤ i) (ih : i+2 ≤ h) :
      2*g (i+1) ≤ g i+g (i+2) := by
    dsimp [g]
    push_cast
    linarith [conv i li ih]
  have fwd (d : Nat) (dh : k+d+1 ≤ h) : g (k+d) ≤ g (k+d+1) := by
    induction d with
    | zero => exact pos (by omega)
    | succ d ih =>
      have v := cv (k+d) (by omega) (by omega)
      have w := ih (by omega)
      change g (k+d+1) ≤ g (k+d+1+1)
      linarith
  have bwd (d : Nat) (dl : l+d+1 ≤ k) : g (k-d) ≤ g (k-d-1) := by
    induction d with
    | zero => exact neg (by omega)
    | succ d ih =>
      have v := cv (k-d-2) (by omega) (by omega)
      have e1 : k-d-2+1 = k-d-1 := by omega
      have e2 : k-d-2+2 = k-d := by omega
      rw [e1,e2] at v
      have w := ih (by omega)
      have e3 : k-(d+1) = k-d-1 := by omega
      rw [e3]
      rw [show k-d-1-1 = k-d-2 by omega]
      linarith
  intro j lj jh
  change g k ≤ g j
  rcases le_total k j with kj | jk
  · have hx (d : Nat) (dh : k+d ≤ h) : g k ≤ g (k+d) := by
      induction d with
      | zero => simp
      | succ d ih => exact (ih (by omega)).trans (fwd d dh)
    have e : k+(j-k) = j := by omega
    simpa only [e] using hx (j-k) (by omega)
  · have hx (d : Nat) (dl : l+d ≤ k) : g k ≤ g (k-d) := by
      induction d with
      | zero => simp
      | succ d ih =>
        have e : k-d-1 = k-(d+1) := by omega
        rw [← e]
        exact (ih (by omega)).trans (bwd d dl)
    have e : k-(k-j) = j := by omega
    simpa only [e] using hx (k-j) (by omega)

/-- The linear-score recurrence for byte spans:
    every best predecessor minimizes just the reweighted prefix cost. -/
theorem endpoint_dp (a b d : Nat → Int) (p : Int) (j q : Nat)
    (Q : Set Nat)
    (hm : ∀ i ∈ Q, d q-a q ≤ d i-a i) :
    ∀ i ∈ Q, d q+(b j-a q)+p ≤ d i+(b j-a i)+p := by
  intro i hi
  linarith [hm i hi]

/-- A prefix encoding exactly meets the hard span cap when each over-cap
    consecutive subchain contains a cut. Object barriers are singleton-cut quotas. -/
theorem cap_iff (starts ends : Nat → Int) (P : Prefix) (n : Nat) (cap : Int)
    (mono : Monotone P) :
    (∀ i j, i ≤ j → j < n → ends j - starts i > cap → 1 ≤ P j - P i) ↔
    (∀ i j, i ≤ j → j < n → P j = P i → ends j - starts i ≤ cap) := by
  constructor
  · intro h i j ij jn same
    by_contra hcap
    have hh := h i j ij jn (lt_of_not_ge hcap)
    omega
  · intro h i j ij jn bad
    have m := mono ij
    by_contra hbad
    have eq : P j = P i := by omega
    linarith [h i j ij jn eq]

theorem integer_support (f : Nat → Int) (l h k : Nat)
    (lk : l ≤ k) (kh : k ≤ h)
    (conv : ∀ i, l ≤ i → i+2 ≤ h → 2*f (i+1) ≤ f i+f (i+2))
    (anti : ∀ i, l ≤ i → i < h → f (i+1) ≤ f i) :
    ∃ p : Int, 0 ≤ p ∧ ∀ j, l ≤ j → j ≤ h → f k+p*↑k ≤ f j+p*↑j := by
  by_cases kl : l < k
  · let p := f (k-1)-f k
    have k1 : k-1+1 = k := by omega
    have h0 := anti (k-1) (by omega) (by omega)
    rw [k1] at h0
    refine ⟨p,sub_nonneg.mpr h0,supporting_step f l h k p lk kh conv ?_ ?_⟩
    · intro _
      have e : (k : Int) = ((k-1 : Nat) : Int)+1 := by exact_mod_cast k1.symm
      rw [e]
      dsimp [p]
      linarith
    · intro ku
      have hv := conv (k-1) (by omega) (by omega)
      rw [k1, show k-1+2 = k+1 by omega] at hv
      push_cast
      dsimp [p]
      linarith
  · by_cases ku : k < h
    · let p := f k-f (k+1)
      refine ⟨p, sub_nonneg.mpr (anti k lk ku), supporting_step f l h k p lk kh conv ?_ ?_⟩
      · omega
      · intro _
        push_cast
        dsimp [p]
        linarith
    · refine ⟨0, le_rfl, supporting_step f l h k 0 lk kh conv ?_ ?_⟩ <;> omega

theorem slope_orders_minima (f : Nat → Int) {i j : Nat} {p q : Int}
    (pq : p < q) (ip : f i+p*↑i ≤ f j+p*↑j) (jq : f j+q*↑j ≤ f i+q*↑i) :
    j ≤ i := by
  by_contra h
  have ij : (i : Int) < (j : Int) := by exact_mod_cast (lt_of_not_ge h)
  nlinarith only [ip,jq,mul_pos (sub_pos.mpr pq) (sub_pos.mpr ij)]

theorem first_integer_price (f : Nat → Int) (l h k : Nat)
    (lk : l ≤ k) (kh : k ≤ h)
    (conv : ∀ i, l ≤ i → i+2 ≤ h → 2*f (i+1) ≤ f i+f (i+2))
    (anti : ∀ i, l ≤ i → i < h → f (i+1) ≤ f i)
    {p : Int} {i : Nat} (ik : i ≤ k) (li : l ≤ i)
    (oi : ∀ j, l ≤ j → j ≤ h → f i+p*↑i ≤ f j+p*↑j)
    (first : ∀ q : Int, 0 ≤ q → (∀ j, l ≤ j → j ≤ h → f k+q*↑k ≤ f j+q*↑j) → p ≤ q) :
    ∀ j, l ≤ j → j ≤ h → f k+p*↑k ≤ f j+p*↑j := by
  obtain ⟨q,q0,oq⟩ := integer_support f l h k lk kh conv anti
  rcases lt_or_eq_of_le (first q q0 oq) with hp | he
  · have e : i = k := Nat.le_antisymm ik
      (slope_orders_minima f hp (oi k lk kh) (oq i li (ik.trans kh)))
    simpa [e] using oi
  · simpa [he] using oq

#print axioms exact_count
#print axioms midpoint_value
#print axioms supporting_step
#print axioms endpoint_dp
#print axioms cap_iff
#print axioms first_integer_price
end Ranges
