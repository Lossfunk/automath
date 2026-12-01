import PolicyTurns
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.List.Basic

noncomputable section
namespace UniformPolicy

def travel (f : ℝ → ℝ) : ℝ → List ℝ → ℝ → ℝ
 | a, [], b => |f b-f a|
 | a, x::xs, b => |f x-f a| + travel f x xs b

def InPath (a b : ℝ) (xs : List ℝ) :=
  (∀ x ∈ xs, a ≤ x ∧ x ≤ b) ∧ xs.Pairwise (· ≤ ·)

theorem inPath_tail {a b x : ℝ} {xs : List ℝ} (h : InPath a b (x::xs)) :
    InPath x b xs := by
  rw [InPath, List.pairwise_cons] at h
  exact ⟨fun y hy => ⟨h.2.1 y hy,(h.1 y (by simp [hy])).2⟩, h.2.2⟩

theorem inPath_left {a b c : ℝ} {xs : List ℝ} (h : InPath a b xs) :
    InPath a c (xs.filter (fun x => decide (x≤c))) := by
  refine ⟨?_,h.2.filter _⟩
  intro x hx
  rw [List.mem_filter] at hx
  exact ⟨(h.1 x hx.1).1,of_decide_eq_true hx.2⟩

theorem inPath_right {a b c : ℝ} {xs : List ℝ} (h : InPath a b xs) :
    InPath c b (xs.filter (fun x => decide (c<x))) := by
  refine ⟨?_,h.2.filter _⟩
  intro x hx
  rw [List.mem_filter] at hx
  exact ⟨(of_decide_eq_true hx.2 : c<x).le,(h.1 x hx.1).2⟩

theorem travel_split (f : ℝ → ℝ) (a b c : ℝ) (xs : List ℝ)
    (h : InPath a b xs) :
    travel f a xs b ≤
    travel f a (xs.filter (fun x => decide (x≤c))) c +
    travel f c (xs.filter (fun x => decide (c<x))) b := by
  induction xs generalizing a with
  | nil =>
    change |f b-f a| ≤ |f c-f a|+|f b-f c|
    have ht := abs_add_le (f c-f a) (f b-f c)
    convert ht using 1 <;> ring
  | cons x xs ih =>
    by_cases hx : x≤c
    · simp only [List.filter_cons,decide_eq_true hx,if_true,
        decide_eq_false (not_lt_of_ge hx),if_false,travel]
      rw [add_assoc]
      exact add_le_add_left (ih x (inPath_tail h)) _
    · have hc : c<x := lt_of_not_ge hx
      have hxs : ∀ y ∈ xs, c<y := fun y hy =>
        hc.trans_le ((inPath_tail h).1 y hy).1
      have eleft : xs.filter (fun y => decide (y≤c)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        simp [not_le_of_gt (hxs y hy)]
      have eright : xs.filter (fun y => decide (c<y)) = xs := by
        apply List.filter_eq_self.mpr
        intro y hy
        simp [hxs y hy]
      simp only [List.filter_cons,decide_eq_false hx,if_false,
        decide_eq_true hc,if_true,eleft,eright,travel]
      rw [← add_assoc]
      apply add_le_add_right
      have ht := abs_add_le (f c-f a) (f x-f c)
      convert ht using 1 <;> ring

theorem travel_mono (f : ℝ → ℝ) (a b : ℝ) (xs : List ℝ)
    (hab : a≤b) (h : InPath a b xs)
    (hf : ∀ x y, a≤x → x≤y → y≤b → f x≤f y) :
    travel f a xs b = f b-f a := by
  induction xs generalizing a with
  | nil => exact abs_of_nonneg (sub_nonneg.mpr (hf a b le_rfl hab le_rfl))
  | cons x xs ih =>
    have hx := h.1 x (by simp)
    rw [travel,abs_of_nonneg (sub_nonneg.mpr (hf a x le_rfl hx.1 hx.2)),
      ih x hx.2 (inPath_tail h) (fun u v hu huv hv => hf u v (hx.1.trans hu) huv hv)]
    ring

theorem travel_neg (f : ℝ → ℝ) (a b : ℝ) (xs : List ℝ) :
    travel (fun t => -f t) a xs b = travel f a xs b := by
  induction xs generalizing a with
  | nil => simp [travel,sub_eq_add_neg,add_comm,abs_sub_comm]; rw [← abs_neg (f a + -f b)]; congr 1 <;> ring
  | cons x xs ih =>
    simp only [travel,ih]
    have eq : -f x - -f a = -(f x-f a) := by ring
    rw [eq,abs_neg]

theorem travel_mono_bound (f : ℝ → ℝ) (a b H : ℝ) (xs : List ℝ)
    (hab : a≤b) (h : InPath a b xs) (hH : ∀ x, a≤x → x≤b → |f x| ≤ H)
    (hf : (∀ x y, a≤x → x≤y → y≤b → f x≤f y) ∨
          (∀ x y, a≤x → x≤y → y≤b → f y≤f x)) :
    travel f a xs b ≤ 2*H := by
  have ha := abs_le.mp (hH a le_rfl hab)
  have hb := abs_le.mp (hH b hab le_rfl)
  rcases hf with hf | hf
  · rw [travel_mono f a b xs hab h hf]
    linarith only [ha.1,hb.2]
  · have eq := travel_mono (fun t => -f t) a b xs hab h
      (fun x y hx hxy hy => neg_le_neg (hf x y hx hxy hy))
    rw [travel_neg] at eq
    rw [eq]
    change -f b - -f a ≤ 2*H
    linarith only [ha.2,hb.1]

theorem travel_quad_bound (f : ℝ → ℝ) (a b H A B C : ℝ) (xs : List ℝ)
    (hab : a≤b) (h : InPath a b xs) (hH : ∀ x, a≤x → x≤b → |f x| ≤ H)
    (hq : ∀ x, a≤x → x≤b → f x=quad A B C x) :
    travel f a xs b ≤ 4*H := by
  have h0 := (abs_nonneg (f a)).trans (hH a le_rfl hab)
  by_cases hl : 0 ≤ 2*A*a+B ∧ 0 ≤ 2*A*b+B
  · apply (travel_mono_bound f a b H xs hab h hH (Or.inl ?_)).trans
    · linarith only [h0]
    intro x y hx hxy hy
    rw [hq x hx (hxy.trans hy),hq y (hx.trans hxy) hy]
    have hs (t : ℝ) (ht : a≤t) (ht' : t≤b) : 0≤2*A*t+B := by
      rcases le_total 0 A with hv | hv
      · exact hl.1.trans (by nlinarith only [mul_nonneg hv (sub_nonneg.mpr ht)])
      · exact hl.2.trans (by nlinarith only [mul_nonneg (neg_nonneg.mpr hv) (sub_nonneg.mpr ht')])
    exact quad_mono A B C x y hxy (hs x hx (hxy.trans hy)) (hs y (hx.trans hxy) hy)
  by_cases hr : 2*A*a+B ≤ 0 ∧ 2*A*b+B ≤ 0
  · apply (travel_mono_bound f a b H xs hab h hH (Or.inr ?_)).trans
    · linarith only [h0]
    intro x y hx hxy hy
    rw [hq x hx (hxy.trans hy),hq y (hx.trans hxy) hy]
    have hs (t : ℝ) (ht : a≤t) (ht' : t≤b) : 2*A*t+B≤0 := by
      rcases le_total 0 A with hv | hv
      · exact (show 2*A*t+B ≤ 2*A*b+B by nlinarith only [mul_nonneg hv (sub_nonneg.mpr ht')]).trans hr.2
      · exact (show 2*A*t+B ≤ 2*A*a+B by nlinarith only [mul_nonneg (neg_nonneg.mpr hv) (sub_nonneg.mpr ht)]).trans hr.1
    exact quad_anti A B C x y hxy (hs x hx (hxy.trans hy)) (hs y (hx.trans hxy) hy)
  have hA : A≠0 := by
    intro e
    rcases le_total 0 B with hv | hv
    · apply hl; simp [e,hv]
    · apply hr; simp [e,hv]
  let d : ℝ := -B/(2*A)
  have e (x : ℝ) : 2*A*x+B = 2*A*(x-d) := by
    dsimp [d]
    field_simp
    <;> ring
  have had : a≤d := by
    by_contra hne
    have ha : 0≤a-d := by linarith only [lt_of_not_ge hne]
    have hb : 0≤b-d := by linarith only [hab,ha]
    rcases le_total 0 (2*A) with hv | hv
    · exact hl ⟨e a ▸ mul_nonneg hv ha, e b ▸ mul_nonneg hv hb⟩
    · exact hr ⟨e a ▸ mul_nonpos_of_nonpos_of_nonneg hv ha,
                e b ▸ mul_nonpos_of_nonpos_of_nonneg hv hb⟩
  have hdb : d≤b := by
    by_contra hne
    have hb : b-d≤0 := by linarith only [lt_of_not_ge hne]
    have ha : a-d≤0 := by linarith only [hab,hb]
    rcases le_total 0 (2*A) with hv | hv
    · exact hr ⟨e a ▸ mul_nonpos_of_nonneg_of_nonpos hv ha,
                e b ▸ mul_nonpos_of_nonneg_of_nonpos hv hb⟩
    · exact hl ⟨e a ▸ mul_nonneg_of_nonpos_of_nonpos hv ha,
                e b ▸ mul_nonneg_of_nonpos_of_nonpos hv hb⟩
  have hside (s t : ℝ) (has : a≤s) (htb : t≤b)
      (hs : (∀ x, s≤x → x≤t → 0≤2*A*x+B) ∨
            (∀ x, s≤x → x≤t → 2*A*x+B≤0)) :
      (∀ x y, s≤x → x≤y → y≤t → f x≤f y) ∨
      (∀ x y, s≤x → x≤y → y≤t → f y≤f x) := by
    rcases hs with hs | hs
    · left
      intro x y hx hxy hy
      rw [hq x (has.trans hx) (hxy.trans (hy.trans htb)),
        hq y (has.trans (hx.trans hxy)) (hy.trans htb)]
      exact quad_mono A B C x y hxy (hs x hx (hxy.trans hy)) (hs y (hx.trans hxy) hy)
    · right
      intro x y hx hxy hy
      rw [hq x (has.trans hx) (hxy.trans (hy.trans htb)),
        hq y (has.trans (hx.trans hxy)) (hy.trans htb)]
      exact quad_anti A B C x y hxy (hs x hx (hxy.trans hy)) (hs y (hx.trans hxy) hy)
  have hleft := hside a d le_rfl hdb (by
    rcases le_total 0 (2*A) with hv | hv
    · exact Or.inr (fun x _ hx => e x ▸ mul_nonpos_of_nonneg_of_nonpos hv (sub_nonpos.mpr hx))
    · exact Or.inl (fun x _ hx => e x ▸ mul_nonneg_of_nonpos_of_nonpos hv (sub_nonpos.mpr hx)))
  have hright := hside d b had le_rfl (by
    rcases le_total 0 (2*A) with hv | hv
    · exact Or.inl (fun x hx _ => e x ▸ mul_nonneg hv (sub_nonneg.mpr hx))
    · exact Or.inr (fun x hx _ => e x ▸ mul_nonpos_of_nonpos_of_nonneg hv (sub_nonneg.mpr hx)))
  exact (travel_split f a b d xs h).trans ((add_le_add
    (travel_mono_bound f a d H _ had (inPath_left h) (fun x hx hy => hH x hx (hy.trans hdb)) hleft)
    (travel_mono_bound f d b H _ hdb (inPath_right h) (fun x hx hy => hH x (had.trans hx) hy) hright)).trans
      (le_of_eq (by ring)))

end UniformPolicy
