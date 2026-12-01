import PolicyPartition
import PolicyEnvelope
import Mathlib.Algebra.BigOperators.Group.List.Basic

noncomputable section
namespace UniformPolicy
open PairedDiscordance

def noCut (cuts : List ℝ) (a b : ℝ) :=
  ∀ c ∈ cuts, ¬(a<c ∧ c<b)

def QuadOn (f : ℝ → ℝ) (a b : ℝ) :=
  ∃ A B C, ∀ x, a≤x → x≤b → f x=quad A B C x

theorem split_lengths (xs : List ℝ) (d : ℝ) :
    (xs.filter (fun c => decide (c<d))).length +
      (xs.filter (fun c => decide (d<c))).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases lt_trichotomy x d with h | rfl | h
    · simp only [List.filter_cons, decide_eq_true h, decide_eq_false (not_lt_of_ge h.le),
        if_true, if_false, List.length_cons, Bool.false_eq_true]
      omega
    · simp only [List.filter_cons, lt_self_iff_false, decide_false, if_false, List.length_cons, Bool.false_eq_true]
      omega
    · simp only [List.filter_cons, decide_eq_true h, decide_eq_false (not_lt_of_ge h.le),
        if_true, if_false, List.length_cons, Bool.false_eq_true]
      omega

theorem travel_cut_bound (f : ℝ → ℝ) (cuts xs : List ℝ) (a b H : ℝ)
    (hab : a≤b) (h : InPath a b xs) (hH : ∀ x, a≤x → x≤b → |f x| ≤ H)
    (hq : ∀ u v, a≤u → v≤b → u≤v → noCut cuts u v → QuadOn f u v) :
    travel f a xs b ≤ 4*((cuts.length:ℝ)+1)*H := by
  have hn : 0 ≤ H := (abs_nonneg (f a)).trans (hH a le_rfl hab)
  induction hnlen : cuts.length using Nat.strong_induction_on generalizing a b cuts xs with
  | h n ih =>
    by_cases ha : noCut cuts a b
    · obtain ⟨A,B,C,hp⟩ := hq a b le_rfl le_rfl hab ha
      refine (travel_quad_bound f a b H A B C xs hab h hH hp).trans ?_
      have hN : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
      nlinarith only [mul_nonneg hN hn]
    · obtain ⟨d, hmem, had, hdb⟩ : ∃ d ∈ cuts, a<d ∧ d<b := by
        simp only [noCut,not_forall,not_not] at ha
        obtain ⟨x, hx, h⟩ := ha
        exact ⟨x, hx, h⟩
      classical
      let rest := cuts.erase d
      let ls := rest.filter (fun c => decide (c<d))
      let rs := rest.filter (fun c => decide (d<c))
      have len : rest.length = cuts.length - 1 := List.length_erase_of_mem hmem
      have hpositive : 0 < cuts.length := List.length_pos_of_mem hmem
      have hs : ls.length + rs.length + 1 ≤ n := by
        have eq : rest.length + 1 = n := by omega
        have hs0 := split_lengths rest d
        change ls.length + rs.length ≤ rest.length at hs0
        omega
      have hpres {z : ℝ} (hz : z∈cuts) (ne : z≠d) : z∈rest :=
        (List.mem_erase_of_ne ne).mpr hz
      have hlq (u v : ℝ) (hu : a≤u) (hv : v≤d) (huv : u≤v) (hc : noCut ls u v) :
          QuadOn f u v := by
        apply hq u v hu (hv.trans hdb.le) huv
        intro z hz hz'
        have hlt : z<d := hz'.2.trans_le hv
        exact hc z (List.mem_filter.mpr ⟨hpres hz (ne_of_lt hlt),decide_eq_true hlt⟩) hz'
      have hrq (u v : ℝ) (hu : d≤u) (hv : v≤b) (huv : u≤v) (hc : noCut rs u v) :
          QuadOn f u v := by
        apply hq u v (had.le.trans hu) hv huv
        intro z hz hz'
        have hlt : d<z := hu.trans_lt hz'.1
        exact hc z (List.mem_filter.mpr ⟨hpres hz (ne_of_gt hlt),decide_eq_true hlt⟩) hz'
      have hl := ih ls.length (by omega) ls _ a d had.le (inPath_left h)
        (fun x hx hx' => hH x hx (hx'.trans hdb.le)) hlq rfl
      have hr := ih rs.length (by omega) rs _ d b hdb.le (inPath_right h)
        (fun x hx hx' => hH x (had.le.trans hx) hx') hrq rfl
      apply (travel_split f a b d xs h).trans ((add_le_add hl hr).trans ?_)
      have hcast : (ls.length:ℝ)+(rs.length:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast hs
      nlinarith only [mul_nonneg (sub_nonneg.mpr hcast) hn]

structure Hinge where
  weight : ℝ
  slope : ℝ
  offset : ℝ

def Hinge.knot (h : Hinge) : ℝ := -h.offset / h.slope
def Hinge.eval (h : Hinge) (x : ℝ) : ℝ := h.weight * posSquare (h.slope*x+h.offset)

theorem Hinge.quad_on (h : Hinge) (a b : ℝ) (hab : a≤b)
    (hn : ¬(a<h.knot ∧ h.knot<b)) : QuadOn h.eval a b := by
  by_cases hz : h.slope=0
  · refine ⟨0,0,h.weight*posSquare h.offset,?_⟩
    intros
    simp [Hinge.eval,quad,hz]
  have hr (x : ℝ) : h.slope*x+h.offset = h.slope*(x-h.knot) := by
    unfold Hinge.knot
    field_simp
    <;> ring
  have sign : (∀ x, a≤x → x≤b → 0≤h.slope*x+h.offset) ∨
      (∀ x, a≤x → x≤b → h.slope*x+h.offset≤0) := by
    by_cases ht : h.knot≤a
    · rcases le_total 0 h.slope with hs | hs
      · exact Or.inl (fun x ha _ => hr x ▸ mul_nonneg hs (sub_nonneg.mpr (ht.trans ha)))
      · exact Or.inr (fun x ha _ => hr x ▸ mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr (ht.trans ha)))
    · have ht' : b≤h.knot := le_of_not_gt (fun hk => hn ⟨lt_of_not_ge ht,hk⟩)
      rcases le_total 0 h.slope with hs | hs
      · exact Or.inr (fun x _ hb => hr x ▸ mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr (hb.trans ht')))
      · exact Or.inl (fun x _ hb => hr x ▸ mul_nonneg_of_nonpos_of_nonpos hs (sub_nonpos.mpr (hb.trans ht')))
  rcases sign with hs | hs
  · refine ⟨h.weight*h.slope^2,h.weight*2*h.slope*h.offset,h.weight*h.offset^2,?_⟩
    intro x hx hx'
    simp only [Hinge.eval,posSquare,max_eq_left (hs x hx hx'),quad]
    ring
  · refine ⟨0,0,0,?_⟩
    intro x hx hx'
    simp [Hinge.eval,posSquare,max_eq_right (hs x hx hx'),quad]

def hingeSum (L : List Hinge) (x : ℝ) : ℝ := (L.map (fun h => h.eval x)).sum

theorem hingeSum_quad (L : List Hinge) (a b : ℝ) (hab : a≤b)
    (hL : noCut (L.map Hinge.knot) a b) : QuadOn (hingeSum L) a b := by
  induction L with
  | nil =>
    exact ⟨0,0,0,by intros; simp [hingeSum,quad]⟩
  | cons h L ih =>
    obtain ⟨A,B,C,hh⟩ := h.quad_on a b hab (hL h.knot (by simp))
    obtain ⟨D,E,F,hL'⟩ := ih (fun c hc => hL c (by simp [hc]))
    refine ⟨A+D,B+E,C+F,?_⟩
    intro x hx hx'
    change h.eval x+hingeSum L x=_
    rw [hh x hx hx', hL' x hx hx']
    unfold quad
    ring

theorem hingeSum_travel (L : List Hinge) (xs : List ℝ) (a b H : ℝ)
    (hab : a≤b) (hx : InPath a b xs)
    (hH : ∀ x, a≤x → x≤b → |hingeSum L x|≤H) :
    travel (hingeSum L) a xs b ≤ 4*((L.length:ℝ)+1)*H := by
  have h := travel_cut_bound (hingeSum L) (L.map Hinge.knot) xs a b H hab hx hH
    (fun u v _ _ huv hn => hingeSum_quad L u v huv hn)
  simpa only [List.length_map] using h

def rampHinges (scale slope offset : ℝ) : List Hinge :=
  [⟨2*scale,slope,offset⟩,⟨-4*scale,slope,offset-1/2⟩,⟨2*scale,slope,offset-1⟩]

theorem rampHinges_eval (scale slope offset x : ℝ) :
    hingeSum (rampHinges scale slope offset) x = scale*ramp (slope*x+offset) := by
  simp only [rampHinges,hingeSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Hinge.eval,ramp]
  rw [show slope*x+(offset-1/2)=slope*x+offset-1/2 by ring,
      show slope*x+(offset-1)=slope*x+offset-1 by ring]
  ring

theorem hingeSum_append (L M : List Hinge) (x : ℝ) :
    hingeSum (L++M) x = hingeSum L x+hingeSum M x := by simp [hingeSum,List.sum_append]

def correctionHinges (origin Δ x₀ x₁ y₀ y₁ : ℝ) : List Hinge :=
  rampHinges 1 (((x₁-x₀)+(y₁-y₀))/2/Δ) (((x₀+y₀)/2-origin)/Δ) ++
  rampHinges (-1/2) ((x₁-x₀)/Δ) ((x₀-origin)/Δ) ++
  rampHinges (-1/2) ((y₁-y₀)/Δ) ((y₀-origin)/Δ)

theorem correctionHinges_eval (origin Δ x₀ x₁ y₀ y₁ t : ℝ) :
    hingeSum (correctionHinges origin Δ x₀ x₁ y₀ y₁) t =
      correction origin Δ (mix t x₀ x₁) (mix t y₀ y₁) := by
  have xa : (x₁-x₀)/Δ*t+(x₀-origin)/Δ = (mix t x₀ x₁-origin)/Δ := by
    simp only [mix,div_mul_eq_mul_div,← add_div]; congr 1 <;> ring
  have ya : (y₁-y₀)/Δ*t+(y₀-origin)/Δ = (mix t y₀ y₁-origin)/Δ := by
    simp only [mix,div_mul_eq_mul_div,← add_div]; congr 1 <;> ring
  have ma : ((x₁-x₀+(y₁-y₀))/2)/Δ*t+((x₀+y₀)/2-origin)/Δ =
      ((mix t x₀ x₁+mix t y₀ y₁)/2-origin)/Δ := by
    simp only [mix,div_mul_eq_mul_div,← add_div]; congr 1 <;> ring
  simp only [correctionHinges,hingeSum_append,rampHinges_eval,xa,ya,ma,correction,smoothed]
  ring

theorem correction_travel (origin Δ x₀ x₁ y₀ y₁ : ℝ) (xs : List ℝ)
    (hx : InPath 0 1 xs) :
    travel (fun t => correction origin Δ (mix t x₀ x₁) (mix t y₀ y₁)) 0 xs 1 ≤
      40*(max |(x₀-y₀)/Δ| |(x₁-y₁)/Δ|)^2 := by
  let L := correctionHinges origin Δ x₀ x₁ y₀ y₁
  have he : hingeSum L = fun t => correction origin Δ (mix t x₀ x₁) (mix t y₀ y₁) :=
    funext (correctionHinges_eval origin Δ x₀ x₁ y₀ y₁)
  rw [← he]
  have ht := hingeSum_travel L xs 0 1 _ ((by norm_num) : (0:ℝ)≤1) hx
    (fun t ht ht' => by rw [he]; exact correction_affine_envelope origin Δ t x₀ x₁ y₀ y₁ ht ht')
  have hl : L.length=9 := rfl
  rw [hl] at ht
  norm_num at ht
  exact ht

end UniformPolicy
#print axioms UniformPolicy.correction_travel
