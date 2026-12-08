import Interpolation

namespace BinaryTrace
open Polynomial

lemma parity_components (q : ℕ) :
    mapV Complex.re (curve Complex.I q)=reProbe ℝ q ∧
    mapV Complex.im (curve Complex.I q)=imProbe ℝ q := by
  induction q with
  | zero => simp [mapV,curve,reProbe,imProbe]
  | succ q ih =>
    obtain ⟨hr,hi⟩ := ih
    have hr' : mapV Complex.re (scale Complex.I (curve Complex.I q)) =
      scale (-1:ℝ) (mapV Complex.im (curve Complex.I q)) := by
      apply coord_ext
      intro j
      simp [mapV_coord,coord_scale,Complex.mul_re]
    have hi' : mapV Complex.im (scale Complex.I (curve Complex.I q)) =
      mapV Complex.re (curve Complex.I q) := by
      apply coord_ext
      intro j
      simp [mapV_coord,coord_scale,Complex.mul_im]
    simp only [mapV,curve,reProbe,imProbe,hr,hi,hr',hi']
    exact ⟨trivial,trivial⟩

lemma response_complex {q : ℕ} (A : Mat ℝ q) :
    mapV (eval₂RingHom Complex.ofRealHom Complex.I) (responsePoly A) =
      mv (mapM Complex.ofReal A) (curve Complex.I q) := by
  unfold responsePoly
  rw [mapV_mv,mapM_comp,mapV_curve]
  have he : (⇑(eval₂RingHom Complex.ofRealHom Complex.I) ∘ (C : ℝ→+*ℝ[X]))=Complex.ofReal := by
    funext x; simp
  rw [he]
  simp

lemma re_mv : ∀ {q} (A : Mat ℝ q) (v : Vec ℂ q),
    mapV Complex.re (mv (mapM Complex.ofReal A) v)=mv A (mapV Complex.re v) := by
  intro q
  induction q with
  | zero => intro A v; simp [mapV,mapM,mv,Complex.mul_re]
  | succ q ih =>
    intro A v
    have ha : ∀ (x y : Vec ℂ q), mapV Complex.re (addV x y) =
      addV (mapV Complex.re x) (mapV Complex.re y) := by
      intro x y
      apply coord_ext
      intro j
      simp [mapV_coord,coord_addV]
    simp [mapV,mapM,mv,ha,ih]

lemma im_mv : ∀ {q} (A : Mat ℝ q) (v : Vec ℂ q),
    mapV Complex.im (mv (mapM Complex.ofReal A) v)=mv A (mapV Complex.im v) := by
  intro q
  induction q with
  | zero => intro A v; simp [mapV,mapM,mv,Complex.mul_im]
  | succ q ih =>
    intro A v
    have ha : ∀ (x y : Vec ℂ q), mapV Complex.im (addV x y) =
      addV (mapV Complex.im x) (mapV Complex.im y) := by
      intro x y
      apply coord_ext
      intro j
      simp [mapV_coord,coord_addV]
    simp [mapV,mapM,mv,ha,ih]

noncomputable def readTrace {q : ℕ} (p : Vec ℝ[X] q) : ℝ :=
  let v := mapV (eval₂RingHom Complex.ofRealHom Complex.I) p
  dot (reProbe ℝ q) (mapV Complex.re v) + dot (imProbe ℝ q) (mapV Complex.im v)

theorem readTrace_correct {q : ℕ} (A : Mat ℝ q) (hA : standing A) :
    readTrace (responsePoly A)=trace A := by
  unfold readTrace
  rw [response_complex]
  dsimp only
  rw [re_mv,im_mv,(parity_components q).1,(parity_components q).2]
  exact parity_trace A hA

/-- All standing matrices admitting the same q+1 real product replies have
identical trace, and readTrace computes it on their unique interpolant. -/
theorem exact_trace_from_replies {q : ℕ} (A B : Mat ℝ q)
    (ha : standing A) (hb : standing B)
    (h : ∀ j≤q, mv A (curve (j:ℝ) q)=mv B (curve (j:ℝ) q)) :
    trace A=trace B := by
  rw [← readTrace_correct A ha,← readTrace_correct B hb,interpolate_response A B h]


def fromCoord {K : Type} : {q : ℕ} → (Ix q→K) → Vec K q
  | 0,f => f ()
  | _+1,f => (fromCoord (fun j=>f (false,j)),fromCoord (fun j=>f (true,j)))

lemma fromCoord_correct {K : Type} : ∀ {q} (f : Ix q→K) (i : Ix q), coord (fromCoord f) i=f i := by
  intro q
  induction q with
  | zero => intro f i; cases i; rfl
  | succ q ih => intro f i; rcases i with ⟨b,j⟩; cases b <;> simp [coord,fromCoord,ih]

noncomputable def interpolateVec {q : ℕ} (R : ℕ→Vec ℝ q) : Vec ℝ[X] q :=
  fromCoord (fun i => Lagrange.interpolate (Finset.range (q+1)) (fun j : ℕ => (j:ℝ))
    (fun j=>coord (R j) i))

theorem interpolateVec_correct {q : ℕ} (A : Mat ℝ q) (R : ℕ→Vec ℝ q)
    (hR : ∀ j≤q,R j=mv A (curve (j:ℝ) q)) :
    interpolateVec R=responsePoly A := by
  apply coord_ext
  intro i
  unfold interpolateVec
  rw [fromCoord_correct]
  let S := Finset.range (q+1)
  let t := fun j : ℕ => (j:ℝ)
  have hi : Set.InjOn t (↑S : Set ℕ) := Nat.cast_injective.injOn
  apply poly_eq_on_nodes q
  · have h := Lagrange.degree_interpolate_lt (r:=fun j=>coord (R j) i) hi
    have hh : (Lagrange.interpolate S t (fun j=>coord (R j) i)).degree < ((q+1:ℕ):WithBot ℕ) := by
      simpa [S] using h
    exact (natDegree_le_iff_degree_le).2 (by exact_mod_cast (Order.le_of_lt_succ hh))
  · exact mv_degree A _ q (curve_degree q) i
  · intro j hj
    have hj' : j∈S := Finset.mem_range.mpr (by omega)
    rw [Lagrange.eval_interpolate_at_node (fun j=>coord (R j) i) hi hj',hR j hj]
    have hh := congrArg (fun r=>coord r i) (response_eval A j)
    dsimp only at hh
    rw [mapV_coord] at hh
    exact hh.symm

/-- Constructive formula: only the finite oracle reply table is needed. -/
theorem finite_trace_algorithm {q : ℕ} (A : Mat ℝ q) (R : ℕ→Vec ℝ q)
    (hA : standing A) (hR : ∀ j≤q,R j=mv A (curve (j:ℝ) q)) :
    readTrace (interpolateVec R)=trace A := by
  rw [interpolateVec_correct A R hR]
  exact readTrace_correct A hA

#print axioms finite_trace_algorithm
#print axioms exact_trace_from_replies
end BinaryTrace
