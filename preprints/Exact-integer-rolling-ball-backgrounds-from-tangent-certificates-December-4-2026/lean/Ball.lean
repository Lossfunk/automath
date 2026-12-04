import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Ball

noncomputable section

def cap (A x : ℝ) := Real.sqrt (A - x^2)

theorem cap_concave (A x y t : ℝ)
    (hx : x^2 ≤ A) (hy : y^2 ≤ A) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * cap A x + (1-t) * cap A y ≤ cap A (t*x+(1-t)*y) := by
  have hsx : (cap A x)^2 = A - x^2 := Real.sq_sqrt (sub_nonneg.mpr hx)
  have hsy : (cap A y)^2 = A - y^2 := Real.sq_sqrt (sub_nonneg.mpr hy)
  have hnon : 0 ≤ (t * (1-t)) * ((x-y)^2 + (cap A x - cap A y)^2) :=
    mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hexact :
      (t*x + (1-t)*y)^2 + (t * cap A x + (1-t) * cap A y)^2 +
          (t * (1-t)) * ((x-y)^2 + (cap A x - cap A y)^2) = A := by
    calc
      _ = t * (x^2 + (cap A x)^2) + (1-t) * (y^2 + (cap A y)^2) := by ring
      _ = A := by rw [hsx,hsy]; ring
  have h2 : (t * cap A x + (1-t) * cap A y)^2 ≤
      A - (t*x+(1-t)*y)^2 := by linarith
  have h3 : 0 ≤ A - (t*x+(1-t)*y)^2 := le_trans (sq_nonneg _) h2
  unfold cap at *
  have he := Real.sq_sqrt h3
  exact (sq_le_sq₀
    (add_nonneg (mul_nonneg ht0 (Real.sqrt_nonneg _))
      (mul_nonneg (sub_nonneg.mpr ht1) (Real.sqrt_nonneg _)))
    (Real.sqrt_nonneg _)).mp (by rw [he]; exact h2)

theorem four_point (A a u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (h1 : a^2 ≤ A) (h2 : (a+u+v)^2 ≤ A) :
    cap A a + cap A (a+u+v) ≤ cap A (a+u) + cap A (a+v) := by
  let t := u / (u+v)
  have hpos : 0 < u+v := by linarith
  have ht0 : 0 ≤ t := div_nonneg hu.le hpos.le
  have ht1 : t ≤ 1 := (div_le_one hpos).2 (by linarith)
  have t1 : t*(a+u+v)+(1-t)*a = a+u := by
    dsimp [t]; field_simp [ne_of_gt hpos]; ring_nf
  have t2 : (1-t)*(a+u+v)+(1-(1-t))*a = a+v := by
    dsimp [t]; field_simp [ne_of_gt hpos]; ring_nf
  have f1 := cap_concave A (a+u+v) a t h2 h1 ht0 ht1
  have f2 := cap_concave A (a+u+v) a (1-t) h2 h1 (by linarith) (by linarith)
  rw [t1] at f1
  rw [t2] at f2
  linarith

def feasible (w x i : ℝ) := -w ≤ x-i ∧ x-i ≤ w

def cost (w : ℝ) (f : ℝ → ℝ) (x i : ℝ) :=
  f i - cap (w^2) (x-i)

def leftMin (w : ℝ) (S : Set ℝ) (f : ℝ → ℝ) (x i : ℝ) : Prop :=
  i ∈ S ∧ feasible w x i ∧ (∀ j ∈ S, feasible w x j →
    cost w f x i ≤ cost w f x j ∧ (cost w f x i = cost w f x j → i ≤ j))

theorem crossing (w x y i j : ℝ) (f : ℝ → ℝ)
    (hxy : x < y) (hij : i < j) (hx : feasible w x j) (hy : feasible w y i) :
    feasible w x i ∧ feasible w y j ∧
      cost w f x i + cost w f y j ≤ cost w f x j + cost w f y i := by
  have ha : (x-j)^2 ≤ w^2 := by
    rcases hx with ⟨l,r⟩
    nlinarith [mul_nonneg (by linarith : 0 ≤ w-(x-j)) (by linarith : 0 ≤ w+(x-j))]
  have hb : (y-i)^2 ≤ w^2 := by
    rcases hy with ⟨l,r⟩
    nlinarith [mul_nonneg (by linarith : 0 ≤ w-(y-i)) (by linarith : 0 ≤ w+(y-i))]
  rcases hx with ⟨hx1,hx2⟩
  rcases hy with ⟨hy1,hy2⟩
  refine ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,?_⟩
  have eq1 : x-j+(j-i)+(y-x) = y-i := by ring
  have eq2 : x-j+(j-i) = x-i := by ring
  have eq3 : x-j+(y-x) = y-j := by ring
  have h := four_point (w^2) (x-j) (j-i) (y-x) (by linarith) (by linarith)
      ha (by rw [eq1]; exact hb)
  rw [eq1,eq2,eq3] at h
  unfold cost
  linarith

theorem monotone_contact (w x y i j : ℝ) (S : Set ℝ) (f : ℝ → ℝ)
    (hxy : x < y) (hx : leftMin w S f x j) (hy : leftMin w S f y i) : j ≤ i := by
  by_contra! hcross
  obtain ⟨hsj,hxj,hjx⟩ := hx
  obtain ⟨hsi,hyi,hiy⟩ := hy
  obtain ⟨hxi,hyj,hm⟩ := crossing w x y i j f hxy hcross hxj hyi
  obtain ⟨hle,htie⟩ := hjx i hsi hxi
  have hl2 := (hiy j hsj hyj).1
  have heq : cost w f x j = cost w f x i := by linarith
  exact (not_le_of_gt hcross) (htie heq)

theorem tangent (r d m : ℝ) (hd : d ≤ r^2) :
    d - (r-m)^2 ≤ 2*m*(r-Real.sqrt (r^2-d)) := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr hd)
  nlinarith [sq_nonneg (m-Real.sqrt (r^2-d))]

theorem all_lower (r m B : ℝ) (D f : ℝ → ℝ) (S : Set ℝ)
    (hm : 0 < m) (hB : ∀ p ∈ S, B ≤ 2*m*f p+D p)
    (p : ℝ) (hp : p ∈ S) (hD : D p ≤ r^2) :
    (B-(r-m)^2)/(2*m) ≤ f p+r-Real.sqrt (r^2-D p) := by
  apply (div_le_iff₀ (by positivity : 0 < 2*m)).2
  have h := tangent r (D p) m hD
  have hb := hB p hp
  linarith

theorem floor_sandwich (l x u : ℝ) (hl : l ≤ x) (hu : x ≤ u)
    (h : ⌊l⌋ = ⌊u⌋) : ⌊x⌋ = ⌊u⌋ :=
  le_antisymm (Int.floor_mono hu) (h ▸ Int.floor_mono hl)

theorem parabola_break (p q x a b : ℤ) :
    a+(x-p)^2 < b+(x-q)^2 ↔ a+p^2-b-q^2 < 2*(p-q)*x := by
  constructor <;> intro h <;> nlinarith

theorem separable_witness
    {X Y : Type*} (f : X → Y → ℤ) (u : X → ℤ) (v : Y → ℤ)
    (row : X → Y) (z : X)
    (hr : ∀ i j, f i (row i) + v (row i) ≤ f i j + v j)
    (hz : ∀ i, f z (row z) + v (row z) + u z ≤ f i (row i) + v (row i) + u i)
    (i : X) (j : Y) :
    f z (row z) + v (row z) + u z ≤ f i j + v j + u i :=
  le_trans (hz i) (add_le_add_right (hr i j) _)

theorem least_contact_recurs (w : ℝ) (S : Set ℝ) (f : ℝ → ℝ) (x m y i j k : ℝ)
    (hx : x < m) (hy : m < y) (h1 : leftMin w S f x i) (h2 : leftMin w S f m j)
    (h3 : leftMin w S f y k) : i ≤ j ∧ j ≤ k :=
  ⟨monotone_contact _ _ _ _ _ _ _ hx h1 h2, monotone_contact _ _ _ _ _ _ _ hy h2 h3⟩

theorem integer_contact (v r : ℤ) (q : ℝ) :
    ⌊(v : ℝ) + r - q⌋ = v + r - ⌈q⌉ := by
  rw [sub_eq_add_neg, add_comm, ← Int.cast_add, Int.floor_add_intCast, Int.floor_neg]
  ring

theorem squared_surd_compare (A B d : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hd : 0 ≤ d) :
    d + Real.sqrt B ≤ Real.sqrt A ↔
       0 ≤ A-B-d^2 ∧ 4*d^2*B ≤ (A-B-d^2)^2 := by
  have ha := Real.sq_sqrt hA
  have hb := Real.sq_sqrt hB
  have hs := Real.sqrt_nonneg B
  have h0 : 0 ≤ 2*d*Real.sqrt B := by positivity
  have hc : (2*d*Real.sqrt B)^2 = 4*d^2*B := by
    calc
      _ = 4*d^2*(Real.sqrt B)^2 := by ring
      _ = _ := by rw [hb]
  constructor
  · intro h
    have h1 := (sq_le_sq₀ (add_nonneg hd hs) (Real.sqrt_nonneg A)).2 h
    have h2 : 2*d*Real.sqrt B ≤ A-B-d^2 := by nlinarith
    have h3 := h0.trans h2
    have h4 := (sq_le_sq₀ h0 h3).2 h2
    exact ⟨h3, by rwa [hc] at h4⟩
  · rintro ⟨h3,h4⟩
    have h2 := (sq_le_sq₀ h0 h3).1 (by rwa [hc])
    apply (sq_le_sq₀ (add_nonneg hd hs) (Real.sqrt_nonneg A)).1
    nlinarith

theorem region_lower (r dMin d vMin v : ℝ) (h : dMin ≤ d) (hi : vMin ≤ v) :
    vMin+r-Real.sqrt (r^2-dMin) ≤ v+r-Real.sqrt (r^2-d) := by
  have hh := Real.sqrt_le_sqrt (show r^2-d ≤ r^2-dMin by linarith)
  linarith

/-- A feasible minimizer exists for a finite image because the center is feasible.
    Here p is any such minimizer, and q the feasible witness from any pass
    (or the center). The parabola witness itself need not be feasible. -/
theorem pixel_certificate (r m B : ℝ) (D f : ℝ → ℝ) (S : Set ℝ)
    (hm : 0 < m) (hB : ∀ p ∈ S, B ≤ 2*m*f p+D p)
    (p q : ℝ) (hp : p ∈ S) (hq : q ∈ S)
    (hD : D p ≤ r^2) (hQ : D q ≤ r^2)
    (hmin : ∀ x ∈ S, D x ≤ r^2 →
      f p+r-Real.sqrt (r^2-D p) ≤ f x+r-Real.sqrt (r^2-D x))
    (hmatch : ⌊(B-(r-m)^2)/(2*m)⌋ = ⌊f q+r-Real.sqrt (r^2-D q)⌋) :
    ⌊f p+r-Real.sqrt (r^2-D p)⌋ = ⌊f q+r-Real.sqrt (r^2-D q)⌋ :=
  floor_sandwich _ _ _ (all_lower r m B D f S hm hB p hp hD) (hmin q hq hQ) hmatch

theorem region_prune (r dMin d vMin v : ℝ) (best : ℤ)
    (hd : dMin ≤ d) (hv : vMin ≤ v)
    (h : best ≤ ⌊vMin+r-Real.sqrt (r^2-dMin)⌋) :
    best ≤ ⌊v+r-Real.sqrt (r^2-d)⌋ :=
  h.trans (Int.floor_mono (region_lower r dMin d vMin v hd hv))

theorem covered_min {X : Type*} (F : X → ℤ) (best : ℤ) (p : X) (keep : X → Prop)
    (hp : F p ≤ best) (visited : ∀ j, keep j → best ≤ F j)
    (pruned : ∀ j, ¬ keep j → best ≤ F j) :
    F p = best ∧ ∀ j, F p ≤ F j := by
  classical
  have hh (j : X) : best ≤ F j := if ht : keep j then visited j ht else pruned j ht
  exact ⟨le_antisymm hp (hh p), fun j => hp.trans (hh j)⟩

#print axioms cap_concave
#print axioms monotone_contact
#print axioms tangent
#print axioms all_lower
#print axioms floor_sandwich
#print axioms parabola_break
#print axioms separable_witness
#print axioms least_contact_recurs
#print axioms integer_contact
#print axioms squared_surd_compare
#print axioms region_lower
#print axioms pixel_certificate
#print axioms region_prune
#print axioms covered_min
end
end Ball
