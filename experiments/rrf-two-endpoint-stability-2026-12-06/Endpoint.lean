import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace RRF

def Q (A B C x : ℝ) := A*x^2+B*x+C

theorem quad_ge (A B C l x r : ℝ)
    (hl : 0 < l) (hlx : l ≤ x) (hxr : x ≤ r)
    (hc : A ≤ 0 ∨ 0 ≤ B ∨ C ≤ 0)
    (hL : 0 ≤ Q A B C l) (hR : 0 ≤ Q A B C r) : 0 ≤ Q A B C x := by
  by_cases ha : A ≤ 0
  · by_cases h : l = r
    · have hx : x=l := by linarith
      rwa [hx]
    have hw : 0 < r-l := by
      have hlt : l < r := lt_of_le_of_ne (hlx.trans hxr) h
      linarith
    have ht : 0 ≤ (r-x)*(x-l) := mul_nonneg (sub_nonneg.mpr hxr) (sub_nonneg.mpr hlx)
    have hneg : A*((r-x)*(x-l)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha ht
    have hi : (r-x)*Q A B C l + (x-l)*Q A B C r ≤ (r-l)*Q A B C x := by
      calc
        _ = (r-l)*Q A B C x + (r-l)*(A*((r-x)*(x-l))) := by unfold Q; ring
        _ ≤ _ := by linarith [mul_nonpos_of_nonneg_of_nonpos hw.le hneg]
    have hj := add_nonneg (mul_nonneg (sub_nonneg.mpr hxr) hL)
      (mul_nonneg (sub_nonneg.mpr hlx) hR)
    exact nonneg_of_mul_nonneg_right (hj.trans hi) hw
  · have hA : 0 ≤ A := (lt_of_not_ge ha).le
    have hx : 0 ≤ x := (hl.le.trans hlx)
    rcases hc with h | h | h
    · contradiction
    · have hh : Q A B C l ≤ Q A B C x := by
        unfold Q
        have hh1 := mul_le_mul_of_nonneg_left (show l^2 ≤ x^2 by nlinarith) hA
        have hh2 := mul_le_mul_of_nonneg_left hlx h
        linarith
      exact hL.trans hh
    · have hh : x*Q A B C l ≤ l*Q A B C x := by
        have hnon := add_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg hl.le hA) hx) (sub_nonneg.mpr hlx))
          (mul_nonneg (neg_nonneg.mpr h) (sub_nonneg.mpr hlx))
        unfold Q
        nlinarith only [hnon]
      exact nonneg_of_mul_nonneg_right ((mul_nonneg hx hL).trans hh) hl

theorem quad_gt (A B C l x r : ℝ)
    (hl : 0 < l) (hlx : l ≤ x) (hxr : x ≤ r)
    (hc : A ≤ 0 ∨ 0 ≤ B ∨ C ≤ 0)
    (hL : 0 < Q A B C l) (hR : 0 < Q A B C r) : 0 < Q A B C x := by
  let e := min (Q A B C l) (Q A B C r)
  have he : 0 < e := lt_min hL hR
  have heL : e ≤ Q A B C l := min_le_left ..
  have heR : e ≤ Q A B C r := min_le_right ..
  have hcase : A ≤ 0 ∨ 0 ≤ B ∨ C-e ≤ 0 := by
    rcases hc with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by linarith))
  have h := quad_ge A B (C-e) l x r hl hlx hxr hcase
    (by unfold Q at *; linarith only [heL]) (by unfold Q at *; linarith only [heR])
  unfold Q at h ⊢
  linarith

noncomputable def two (a b x : ℝ) := 1/(x+a)+1/(x+b)
noncomputable def one (a x : ℝ) := 1/(x+a)

theorem two_clear (a b c d x : ℝ)
    (ha : 0 < x+a) (hb : 0 < x+b) (hc : 0 < x+c) (hd : 0 < x+d) :
    ((x+a)*(x+b)*(x+c)*(x+d))*(two a b x-two c d x) =
      Q (c+d-a-b) (2*(c*d-a*b)) ((a+b)*c*d-(c+d)*a*b) x := by
  unfold two Q
  field_simp [ha.ne',hb.ne',hc.ne',hd.ne']
  ring

theorem two_coeffs (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) :
    c+d-a-b ≤ 0 ∨ 0 ≤ 2*(c*d-a*b) ∨ (a+b)*c*d-(c+d)*a*b ≤ 0 := by
  by_cases h : c+d-a-b ≤ 0
  · exact Or.inl h
  by_cases j : 0 ≤ 2*(c*d-a*b)
  · exact Or.inr (Or.inl j)
  right; right
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a+b by linarith) (show c*d-a*b ≤ 0 by linarith),
    mul_nonneg (show 0 ≤ c+d-a-b by linarith) (mul_nonneg ha.le hb.le)]

theorem two_one_clear (a b c x : ℝ)
    (ha : 0 < x+a) (hb : 0 < x+b) (hc : 0 < x+c) :
    ((x+a)*(x+b)*(x+c))*(two a b x-one c x) =
      Q 1 (2*c) (c*(a+b)-a*b) x := by
  unfold one two Q
  field_simp [ha.ne',hb.ne',hc.ne']
  ring

theorem one_one_clear (a b x : ℝ)
    (ha : 0 < x+a) (hb : 0 < x+b) :
    ((x+a)*(x+b))*(one a x-one b x) = b-a := by
  unfold one
  field_simp [ha.ne',hb.ne']

/-- General interval lemma: multiply a score difference by a positive denominator,
    then show the resulting quadratic cannot be positive on both sides of a dip. -/
theorem interval_of_clear (f D : ℝ → ℝ) (A B C l x r : ℝ)
    (hl : 0 < l) (hlx : l ≤ x) (hxr : x ≤ r)
    (hpos : ∀ t, 0 < t → 0 < D t)
    (hclear : ∀ t, 0 < t → D t * f t = Q A B C t)
    (hcoef : A ≤ 0 ∨ 0 ≤ B ∨ C ≤ 0) :
    ((0 ≤ f l ∧ 0 ≤ f r) → 0 ≤ f x) ∧ ((0 < f l ∧ 0 < f r) → 0 < f x) := by
  have hx := hl.trans_le hlx
  have hr := hx.trans_le hxr
  constructor
  · rintro ⟨hL,hR⟩
    have h1 : 0 ≤ Q A B C l := hclear l hl ▸ mul_nonneg (hpos l hl).le hL
    have h2 : 0 ≤ Q A B C r := hclear r hr ▸ mul_nonneg (hpos r hr).le hR
    have h := quad_ge A B C l x r hl hlx hxr hcoef h1 h2
    rw [← hclear x hx] at h
    exact nonneg_of_mul_nonneg_right h (hpos x hx)
  · rintro ⟨hL,hR⟩
    have h1 : 0 < Q A B C l := hclear l hl ▸ mul_pos (hpos l hl) hL
    have h2 : 0 < Q A B C r := hclear r hr ▸ mul_pos (hpos r hr) hR
    have h := quad_gt A B C l x r hl hlx hxr hcoef h1 h2
    rw [← hclear x hx] at h
    exact pos_of_mul_pos_right h (hpos x hx).le


inductive Profile
  | oneRank (a : ℝ)
  | twoRanks (a b : ℝ)

def valid : Profile → Prop
  | .oneRank a => 0 < a
  | .twoRanks a b => 0 < a ∧ 0 < b

noncomputable def score (p : Profile) (x : ℝ) : ℝ :=
  match p with
  | .oneRank a => one a x
  | .twoRanks a b => two a b x

/-- For two equal-weight input lists, positive and strictly positive
    score differences are interval-convex in the rank constant. -/
theorem score_interval (p q : Profile) (l x r : ℝ)
    (hp : valid p) (hq : valid q) (hl : 0 < l) (hlx : l ≤ x) (hxr : x ≤ r) :
    ((score q l ≤ score p l ∧ score q r ≤ score p r) → score q x ≤ score p x) ∧
    ((score q l < score p l ∧ score q r < score p r) → score q x < score p x) := by
  suffices H : ((0 ≤ score p l-score q l ∧ 0 ≤ score p r-score q r) →
      0 ≤ score p x-score q x) ∧ ((0 < score p l-score q l ∧ 0 < score p r-score q r) →
      0 < score p x-score q x) by
    simpa only [sub_nonneg, sub_pos] using H
  cases p with
  | oneRank a =>
    have ha : 0 < a := hp
    cases q with
    | oneRank b =>
      have hb : 0 < b := hq
      exact interval_of_clear _ (fun t => (t+a)*(t+b)) 0 0 (b-a) l x r hl hlx hxr
        (fun t ht => mul_pos (add_pos ht ha) (add_pos ht hb))
        (fun t ht => by simpa [Q,score] using one_one_clear a b t (add_pos ht ha) (add_pos ht hb))
        (Or.inl le_rfl)
    | twoRanks b c =>
      obtain ⟨hb,hc⟩ := hq
      refine interval_of_clear (fun t => one a t-two b c t) (fun t => (t+b)*(t+c)*(t+a)) (-1) (-2*a) (b*c-a*(b+c)) l x r hl hlx hxr
        (fun t ht => mul_pos (mul_pos (add_pos ht hb) (add_pos ht hc)) (add_pos ht ha)) ?_
        (Or.inl (by norm_num))
      intro t ht
      change (t+b)*(t+c)*(t+a)*(one a t-two b c t) = _
      rw [show one a t-two b c t = -(two b c t - one a t) by ring, mul_neg,
        two_one_clear b c a t (add_pos ht hb) (add_pos ht hc) (add_pos ht ha)]
      unfold Q; ring
  | twoRanks a b =>
    obtain ⟨ha,hb⟩ := hp
    cases q with
    | oneRank c =>
      have hc : 0<c := hq
      exact interval_of_clear _ (fun t => (t+a)*(t+b)*(t+c)) 1 (2*c) (c*(a+b)-a*b) l x r hl hlx hxr
        (fun t ht => mul_pos (mul_pos (add_pos ht ha) (add_pos ht hb)) (add_pos ht hc))
        (fun t ht => two_one_clear a b c t (add_pos ht ha) (add_pos ht hb) (add_pos ht hc))
        (Or.inr (Or.inl (by linarith)))
    | twoRanks c d =>
      obtain ⟨hc,hd⟩ := hq
      exact interval_of_clear _ (fun t => (t+a)*(t+b)*(t+c)*(t+d))
        (c+d-a-b) (2*(c*d-a*b)) ((a+b)*c*d-(c+d)*a*b) l x r hl hlx hxr
        (fun t ht => mul_pos (mul_pos (mul_pos (add_pos ht ha) (add_pos ht hb)) (add_pos ht hc)) (add_pos ht hd))
        (fun t ht => two_clear a b c d t (add_pos ht ha) (add_pos ht hb) (add_pos ht hc) (add_pos ht hd))
        (two_coeffs a b c d ha hb)

def ahead (p q : Profile) (winTie : Bool) (t : ℝ) : Prop :=
    if winTie then score q t ≤ score p t else score q t < score p t

theorem ahead_interval (p q : Profile) (winTie : Bool) (l x r : ℝ)
    (hp : valid p) (hq : valid q) (hl : 0 < l) (hlx : l ≤ x) (hxr : x ≤ r)
    (hL : ahead p q winTie l) (hR : ahead p q winTie r) : ahead p q winTie x := by
  have h := score_interval p q l x r hp hq hl hlx hxr
  cases winTie
  · exact h.2 ⟨hL,hR⟩
  · exact h.1 ⟨hL,hR⟩

/-- A separating set of top results stays separating over the whole interval. -/
theorem same_cut_stays {Id : Type} (p : Id → Profile) (tie : Id → Id → Bool)
    (S : Set Id) (l x r : ℝ) (hp : ∀ i, valid (p i))
    (hl : 0 < l) (hlx : l ≤ x) (hxr : x ≤ r)
    (hL : ∀ i ∈ S, ∀ j ∉ S, ahead (p i) (p j) (tie i j) l)
    (hR : ∀ i ∈ S, ∀ j ∉ S, ahead (p i) (p j) (tie i j) r) :
    ∀ i ∈ S, ∀ j ∉ S, ahead (p i) (p j) (tie i j) x := by
  intro i hi j hj
  exact ahead_interval _ _ _ l x r (hp i) (hp j) hl hlx hxr (hL i hi j hj) (hR i hi j hj)

noncomputable def threeGap (x : ℝ) :=
    1/(x+19)+1/(x+74)+1/(x+21) - (1/(x+36)+1/(x+55)+1/(x+14))

theorem three_failure : threeGap 1 < 0 ∧ 0 < threeGap 20 ∧ threeGap 100 < 0 := by
  norm_num [threeGap]

#print axioms score_interval
#print axioms ahead_interval
#print axioms same_cut_stays
#print axioms three_failure

noncomputable def weightedGap (x : ℝ) := (1/(x+1)+30/(x+8))-(1/(x+100)+30/(x+7))

theorem unequal_weight_failure : 0 < weightedGap 1 ∧ weightedGap 10 < 0 ∧ 0 < weightedGap 100 := by
  norm_num [weightedGap]

#print axioms unequal_weight_failure
end RRF
