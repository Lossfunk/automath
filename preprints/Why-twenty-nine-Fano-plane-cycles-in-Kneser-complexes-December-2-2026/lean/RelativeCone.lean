import RelativeFaces
import SquareZeroCancellation
import FiniteConeComparison

open scoped BigOperators
namespace KneserIntegral.SignedFaces
variable {I : Type*} [LinearOrder I] [Fintype I]
variable (F G : Finset I → Prop)
variable (v : I)
variable (fdel : ∀ b, F b → ∀ i, F (b.erase i))
variable (gdel : ∀ b, G b → ∀ i, G (b.erase i))
variable (fins : ∀ b, F b → F (insert v b))
variable (gins : ∀ b, G b → G (insert v b))

def lower (b : OffFace F G) : OffFace F G :=
  ⟨⟨b.val.val.erase v, fdel _ b.val.property _⟩, by
    intro h
    change G (b.val.val.erase v) at h
    apply b.property
    by_cases hv : v ∈ b.val.val
    · have hh := gins _ h
      rwa [Finset.insert_erase hv] at hh
    · rwa [Finset.erase_eq_of_not_mem hv] at h⟩

def upper (b : OffFace F G) : OffFace F G :=
  ⟨⟨insert v b.val.val, fins _ b.val.property⟩, by
    intro h
    change G (insert v b.val.val) at h
    have hh := gdel _ h v
    by_cases hv : v ∈ b.val.val
    · rw [Finset.insert_eq_of_mem hv] at h
      exact b.property h
    · rw [Finset.erase_insert hv] at hh
      exact b.property hh⟩

theorem lower_upper (b : OffFace F G) (hb : v ∉ b.val.val) :
    lower F G v fdel gins (upper F G v gdel fins b) = b := by
  apply Subtype.ext
  apply Subtype.ext
  exact Finset.erase_insert hb

theorem upper_lower (b : OffFace F G) (hb : v ∈ b.val.val) :
    upper F G v gdel fins (lower F G v fdel gins b) = b := by
  apply Subtype.ext
  apply Subtype.ext
  exact Finset.insert_erase hb

theorem sign_sq_mul (b : Finset I) (i : I) (z : ℤ) :
    sign b i * (sign b i * z) = z := by
  rw [← mul_assoc]
  unfold sign
  rw [← mul_pow]
  simp

def insertMap : (OffFace F G → ℤ) →ₗ[ℤ] (OffFace F G → ℤ) where
  toFun x b := if v ∈ b.val.val then sign b.val.val v * x (lower F G v fdel gins b) else 0
  map_add' x y := by funext b; by_cases h : v ∈ b.val.val <;> simp [h,mul_add]
  map_smul' c x := by funext b; by_cases h : v ∈ b.val.val <;> simp [h,mul_left_comm]

theorem insertMap_at (x : OffFace F G → ℤ) (b : OffFace F G) :
    insertMap F G v fdel gins x b =
    if v ∈ b.val.val then sign b.val.val v * x (lower F G v fdel gins b) else 0 :=
  rfl

theorem diff_at_lower (x : OffFace F G → ℤ) (hx : ∀ b : OffFace F G, v ∉ b.val.val → x b = 0)
    (a : OffFace F G) (ha : v ∉ a.val.val) :
    (relative F G fdel gdel).d x a =
      sign (upper F G v gdel fins a).val.val v * x (upper F G v gdel fins a) := by
  classical
  rw [relative_d]
  let u := upper F G v gdel fins a
  rw [Finset.sum_eq_single u]
  · change coeff a.val.val u.val.val * x u = sign u.val.val v * x u
    have hv : v ∈ u.val.val := Finset.mem_insert_self _ _
    have hu : u.val.val.erase v = a.val.val := Finset.erase_insert ha
    rw [← coeff_of_erase u.val.val hv,hu]
  · intro b _ hbu
    by_cases hb : v ∈ b.val.val
    · have hz : coeff a.val.val b.val.val = 0 := by
        by_contra hc
        obtain ⟨i,hi,he⟩ := coeff_support hc
        have hiv : i=v := by
          by_contra h
          exact ha (he ▸ Finset.mem_erase.mpr ⟨Ne.symm h,hb⟩)
        subst i
        apply hbu
        apply Subtype.ext
        apply Subtype.ext
        change b.val.val = insert v a.val.val
        rw [he,Finset.insert_erase hb]
      simp [hz]
    · simp [hx b hb]
  · simp

include fins in
theorem relative_cone_contraction (x : OffFace F G → ℤ) :
    (relative F G fdel gdel).d (insertMap F G v fdel gins x) +
      insertMap F G v fdel gins ((relative F G fdel gdel).d x) = x := by
  let d := relative F G fdel gdel
  let h := insertMap F G v fdel gins
  have hz (x : OffFace F G → ℤ) (a : OffFace F G) (ha : v ∉ a.val.val) : h x a=0 :=
    if_neg ha
  have hdh (x : OffFace F G → ℤ) : h (d.d (h x)) = h x := by
    funext b
    change (if v ∈ b.val.val then sign b.val.val v * d.d (h x) (lower F G v fdel gins b) else 0) = _
    by_cases hb : v ∈ b.val.val
    · rw [if_pos hb,diff_at_lower F G v fdel gdel fins _ (hz x) _ (Finset.not_mem_erase _ _),
        upper_lower F G v fdel gdel fins gins b hb,sign_sq_mul]
    · rw [if_neg hb,hz x b hb]
  let y := d.projection h x
  have hhy : ∀ x, h (h x) = 0 := by
    intro x
    funext b
    change (if v ∈ b.val.val then sign b.val.val v * h x (lower F G v fdel gins b) else 0) = 0
    rw [hz x _ (Finset.not_mem_erase _ _)]
    simp
  have he := (d.mem_remainder h y).mp (d.projection_remainder h hhy hdh x)
  have hl (a : OffFace F G) (ha : v ∉ a.val.val) : y a = 0 := by
    have e := congrFun he.1 (upper F G v gdel fins a)
    change (if v ∈ (insert v a.val.val) then _ else 0) = 0 at e
    rw [if_pos (Finset.mem_insert_self _ _),lower_upper F G v fdel gdel fins gins a ha] at e
    exact (mul_eq_zero.mp e).resolve_left (sign_unit _ _).ne_zero
  have hY : y = 0 := by
    funext b
    by_cases hb : v ∈ b.val.val
    · let a := lower F G v fdel gins b
      have ha : v ∉ a.val.val := Finset.not_mem_erase _ _
      have e := congrFun he.2 (upper F G v gdel fins a)
      change (if v ∈ insert v a.val.val then _ else 0) = 0 at e
      rw [if_pos (Finset.mem_insert_self _ _),lower_upper F G v fdel gdel fins gins a ha,
        diff_at_lower F G v fdel gdel fins y hl a ha,
        upper_lower F G v fdel gdel fins gins b hb] at e
      exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sign_unit _ _).ne_zero)).resolve_left
        (sign_unit _ _).ne_zero
    · exact hl b hb
  change d.d (h x) + h (d.d x) = x
  change d.projection h x = 0 at hY
  rw [SquareZero.Complex.projection_apply] at hY
  exact (sub_eq_zero.mp (show x - (d.d (h x) + h (d.d x)) = 0 by rw [← sub_sub]; exact hY)).symm

include v gins fins in
theorem relative_cone_acyclic : (relative F G fdel gdel).Acyclic := by
  intro x hx
  refine ⟨insertMap F G v fdel gins x,?_⟩
  simpa [hx] using relative_cone_contraction F G v fdel gdel fins gins x

end KneserIntegral.SignedFaces

#print axioms KneserIntegral.SignedFaces.relative_cone_acyclic
