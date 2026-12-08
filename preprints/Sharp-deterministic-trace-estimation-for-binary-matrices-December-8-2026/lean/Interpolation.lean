import TensorBase
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Lagrange

namespace BinaryTrace
open Polynomial Finset

@[reducible] def Ix : ℕ → Type
  | 0 => Unit
  | q+1 => Bool × Ix q

def coord {K : Type} : {q : ℕ} → Vec K q → Ix q → K
  | 0,v,_ => v
  | q+1,v,p => if p.1 then coord v.2 p.2 else coord v.1 p.2

theorem coord_ext {K : Type} : ∀ {q} (u v : Vec K q), (∀ i, coord u i=coord v i) → u=v := by
  intro q
  induction q with
  | zero => intro u v h; exact h ()
  | succ q ih =>
    intro u v h
    exact Prod.ext (ih _ _ (fun i=>by simpa [coord] using h (false,i)))
      (ih _ _ (fun i=>by simpa [coord] using h (true,i)))

def mapV {K L : Type} (f : K→L) : {q : ℕ} → Vec K q → Vec L q
  | 0,v => f v
  | q+1,v => (mapV f v.1,mapV f v.2)

def mapM {K L : Type} (f : K→L) : {q : ℕ} → Mat K q → Mat L q
  | 0,A => f A
  | q+1,A => ((mapM f A.1.1,mapM f A.1.2),(mapM f A.2.1,mapM f A.2.2))

lemma mapV_coord {K L : Type} (f : K→L) : ∀ {q} (v : Vec K q) (i : Ix q),
    coord (mapV f v) i=f (coord v i) := by
  intro q; induction q with
  | zero => intro v i; rfl
  | succ q ih =>
    intro v i
    rcases i with ⟨b,j⟩
    cases b <;> simp [coord,mapV,ih]

lemma mapV_add {K L : Type} [CommRing K] [CommRing L] (f : K→+*L) :
    ∀ {q} (x y : Vec K q), mapV f (addV x y)=addV (mapV f x) (mapV f y) := by
  intro q; induction q with
  | zero => intro x y; exact map_add f x y
  | succ q ih => intro x y; simp [mapV,addV,ih]

lemma mapV_scale {K L : Type} [CommRing K] [CommRing L] (f : K→+*L) :
    ∀ {q} (a : K) (x : Vec K q), mapV f (scale a x)=scale (f a) (mapV f x) := by
  intro q; induction q with
  | zero => intro a x; exact map_mul f a x
  | succ q ih => intro a x; simp [mapV,scale,ih]

lemma mapV_mv {K L : Type} [CommRing K] [CommRing L] (f : K→+*L) :
    ∀ {q} (A : Mat K q) (x : Vec K q), mapV f (mv A x)=mv (mapM f A) (mapV f x) := by
  intro q; induction q with
  | zero => intro A x; exact map_mul f A x
  | succ q ih => intro A x; simp [mv,mapV,mapM,mapV_add,ih]

lemma mapM_comp {K L M : Type} (f : K→L) (g : L→M) :
    ∀ {q} (A : Mat K q), mapM g (mapM f A)=mapM (g ∘ f) A := by
  intro q; induction q with
  | zero => intro A; rfl
  | succ q ih => intro A; simp [mapM,ih]

lemma mapM_id {K : Type} : ∀ {q} (A : Mat K q), mapM id A=A := by
  intro q; induction q with
  | zero => intro A; rfl
  | succ q ih => intro A; simp [mapM,ih]

def curve {K : Type} [One K] [Mul K] (t : K) : (q : ℕ) → Vec K q
  | 0 => (1:K)
  | q+1 => (curve t q,scale t (curve t q))

lemma mapV_curve {K L : Type} [CommRing K] [CommRing L] (f : K→+*L) (t : K) :
    ∀ q, mapV f (curve t q)=curve (f t) q := by
  intro q; induction q with
  | zero => exact map_one f
  | succ q ih => simp [curve,mapV,mapV_scale,ih]

lemma coord_scale {K : Type} [CommRing K] : ∀ {q} (a : K) (x : Vec K q) (i : Ix q),
    coord (scale a x) i=a*coord x i := by
  intro q; induction q with
  | zero => intro a x i; rfl
  | succ q ih => intro a x i; rcases i with ⟨b,j⟩; cases b <;> simp [coord,scale,ih]

lemma coord_addV {K : Type} [CommRing K] : ∀ {q} (x y : Vec K q) (i : Ix q),
    coord (addV x y) i=coord x i+coord y i := by
  intro q; induction q with
  | zero => intro x y i; rfl
  | succ q ih => intro x y i; rcases i with ⟨b,j⟩; cases b <;> simp [coord,addV,ih]

lemma curve_degree : ∀ q (i : Ix q),
    (coord (curve (X : ℝ[X]) q) i).natDegree≤q := by
  intro q; induction q with
  | zero => intro i; simp [curve,coord]
  | succ q ih =>
    intro i; rcases i with ⟨b,j⟩
    cases b
    · simp only [curve,coord,Bool.false_eq_true,if_false]; exact (ih j).trans (by omega)
    · simp only [curve,coord,if_true,coord_scale]
      exact natDegree_mul_le.trans (by rw [natDegree_X]; have := ih j; omega)

lemma mv_degree : ∀ {q} (A : Mat ℝ q) (v : Vec ℝ[X] q) (d : ℕ),
    (∀ i, (coord v i).natDegree≤d) →
    ∀ i, (coord (mv (mapM C A) v) i).natDegree≤d := by
  intro q; induction q with
  | zero =>
    intro A v d hv i
    change (C A*v).natDegree≤d
    exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact hv ())
  | succ q ih =>
    intro A v d hv i
    have h0 : ∀ j, (coord v.1 j).natDegree≤d := fun j=>by simpa [coord] using hv (false,j)
    have h1 : ∀ j, (coord v.2 j).natDegree≤d := fun j=>by simpa [coord] using hv (true,j)
    rcases i with ⟨b,j⟩
    cases b <;> simp only [mv,mapM,coord,Bool.false_eq_true,if_false,if_true,coord_addV] <;>
      exact (natDegree_add_le _ _).trans (max_le (ih _ _ _ h0 j) (ih _ _ _ h1 j))

noncomputable def responsePoly {q : ℕ} (A : Mat ℝ q) : Vec ℝ[X] q :=
  mv (mapM C A) (curve X q)

lemma response_eval {q : ℕ} (A : Mat ℝ q) (t : ℝ) :
    mapV (evalRingHom t) (responsePoly A)=mv A (curve t q) := by
  unfold responsePoly
  rw [mapV_mv,mapM_comp,mapV_curve]
  have he : (⇑(evalRingHom t) ∘ (C : ℝ→+*ℝ[X]))=id := by funext x; simp
  rw [he,mapM_id]
  simp

lemma poly_eq_on_nodes (q : ℕ) (p r : ℝ[X]) (hp : p.natDegree≤q) (hr : r.natDegree≤q)
    (h : ∀ j≤q, p.eval (j:ℝ)=r.eval (j:ℝ)) : p=r := by
  by_contra hn
  let s := p-r
  have hs : s≠0 := sub_ne_zero.mpr hn
  let nodes := (range (q+1)).image (fun j : ℕ => (j:ℝ))
  have hnodes : nodes.card=q+1 := by
    unfold nodes
    rw [card_image_of_injective _ Nat.cast_injective,card_range]
  have hsub : nodes ⊆ s.roots.toFinset := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    rw [Multiset.mem_toFinset,mem_roots hs]
    have hj' := mem_range.mp hj
    simp [IsRoot,s,h j (by omega)]
  have hh := (card_le_card hsub).trans (Multiset.toFinset_card_le _)
  rw [hnodes] at hh
  have hz := card_roots' s
  have hdeg : s.natDegree≤q := (natDegree_sub_le _ _).trans (max_le hp hr)
  omega

/-- The q+1 full real oracle replies determine the entire vector-valued
response polynomial. -/
theorem interpolate_response {q : ℕ} (A B : Mat ℝ q)
    (h : ∀ j≤q, mv A (curve (j:ℝ) q)=mv B (curve (j:ℝ) q)) :
    responsePoly A=responsePoly B := by
  apply coord_ext
  intro i
  apply poly_eq_on_nodes q
  · exact mv_degree A _ q (curve_degree q) i
  · exact mv_degree B _ q (curve_degree q) i
  · intro j hj
    have ha := congrArg (fun z=>coord z i) (response_eval A j)
    have hb := congrArg (fun z=>coord z i) (response_eval B j)
    dsimp only at ha hb
    rw [mapV_coord] at ha hb
    exact ha.trans ((congrArg (fun z=>coord z i) (h j hj)).trans hb.symm)

#print axioms interpolate_response
end BinaryTrace
