import PolicyBand

noncomputable section
open scoped BigOperators
namespace UniformPolicy
open PairedDiscordance
attribute [local instance] Classical.propDecidable

theorem product_succ {A : Type} [Fintype A] (p : A→ℝ) (n : ℕ) (F : (Fin (n+1)→A)→ℝ) :
    (∑ w,productMass (fun _ => p) w * F w) =
      ∑ x, p x * ∑ w : Fin n→A,productMass (fun _ => p) w * F (Fin.cons x w) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => A)
  have h :
      (∑ v : A × (Fin n→A),productMass (fun _ => p) (e v) * F (e v)) =
      (∑ w,productMass (fun _ => p) w * F w) := Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [← h,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  simp only [e,Fin.consEquiv,Equiv.coe_fn_mk,productMass,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc]

theorem randomized_collect {T O X Y A : Type} [Fintype O] [Fintype X] [Fintype A]
    (L : QueryLaw T O) (q : X→Query T O Y) (px : X→ℝ) (pa : A→ℝ) (f : Y→ℝ→ℝ) (g : A→ℝ→ℝ)
    (h : ∀ H : (ℝ→ℝ)→ℝ, (∑ x,px x*(q x).expect L (fun y => H (f y)))=∑ a,pa a*H (g a))
    (k : ℕ) (F : List (ℝ→ℝ)→ℝ) :
    (∑ s : Fin k→X, productMass (fun _ => px) s *
      (Query.collect k (fun j => q (s j))).expect L (fun ys => F (ys.map f))) =
      ∑ w : Fin k→A,productMass (fun _ => pa) w * F (List.ofFn (fun j => g (w j))) := by
  induction k generalizing F with
  | zero => simp [productMass,Query.collect,Query.expect]
  | succ k ih =>
    rw [product_succ px k (fun s => (Query.collect (k+1) (fun j => q (s j))).expect L (fun ys => F (ys.map f))),
      product_succ pa k (fun w => F (List.ofFn (fun j => g (w j))))]
    simp only [Query.collect,Fin.cons_zero,Fin.cons_succ,Query.expect_bind,Query.expect,List.map_cons,List.ofFn_succ]
    let D (y : ℝ→ℝ) : ℝ := ∑ t : Fin k→A,productMass (fun _ => pa) t * F (y::List.ofFn (fun j => g (t j)))
    change (∑ x,px x*∑ s : Fin k→X,productMass (fun _ => px) s*(q x).expect L
      (fun y => (Query.collect k (fun j => q (s j))).expect L (fun ys => F (f y::ys.map f)))) =
      ∑ a,pa a*D (g a)
    rw [← h D]
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    have ex (r : Query T O Y) (K : (Fin k→X)→Y→ℝ) :
        (∑ s : Fin k→X,productMass (fun _ => px) s*r.expect L (K s)) =
          r.expect L (fun y => ∑ s : Fin k→X,productMass (fun _ => px) s*K s y) := by
      induction r with
      | pure y => rfl
      | ask t z h =>
        simp only [Query.expect,Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro o _
        simp_rw [mul_left_comm (productMass (fun _ => px) _) (L.mass t o),← Finset.mul_sum,h]
    rw [ex]
    congr 1
    funext y
    exact ih (fun ys => F (f y::ys))

variable {T : Type} [Fintype T] [Nonempty T]

def actualStudyWeight (J N k : ℕ) (w : Fin k→Schedule T J N) : ℝ :=
  productMass (fun _ => scheduleMass J N) w

theorem randomizedStudy_law (L : QueryLaw T SignedPair) (origin Δ : ℝ) (m J N B k : ℕ)
    (F : List (ℝ→ℝ)→ℝ) :
    (∑ s : Fin k→Schedule T J N,actualStudyWeight J N k s *
      (studyQuery origin Δ m J N B k s).expect L (fun ys => F (ys.map (fun R => R.getD (fun _ => 0))))) =
       ∑ w,studyMass L origin Δ m J N k w *
          F (List.ofFn (fun j => reportedCurve origin Δ m J N B (w j))) :=
  randomized_collect L (blockQuery origin Δ m J N B) (scheduleMass J N)
    (panelBlockMass L origin Δ m J N) (fun R => R.getD (fun _ => 0))
    (reportedCurve origin Δ m J N B) (randomizedBlock_law L origin Δ m J N B) k F

theorem sum_map_expect {O Y X : Type} [Fintype O] [Fintype X] (L : QueryLaw T O)
    (r : Query T O Y) (p : X→ℝ) (K : X→Y→ℝ) :
    (∑ x,p x * r.expect L (K x)) = r.expect L (fun y => ∑ x,p x*K x y) := by
  induction r with
  | pure y => rfl
  | ask t z h =>
    simp only [Query.expect,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro o _
    simp_rw [mul_left_comm (p _) (L.mass t o),← Finset.mul_sum,h]

def intervalFold (ε : ℝ) (xs ys : List (ℝ→ℝ)) : ℝ→ℝ×ℝ :=
  fun t => confidenceInterval ε (median (xs.map (fun f => f t))) (median (ys.map (fun f => f t)))

theorem actual_band_law (L : QueryLaw T SignedPair) (τ Δ ε : ℝ) (m J N B k : ℕ)
    (F : (ℝ→ℝ×ℝ)→ℝ) :
    (∑ l : Fin k→Schedule T J N, actualStudyWeight J N k l *
      ∑ u : Fin k→Schedule T J N, actualStudyWeight J N k u *
        (twoBracketQuery τ Δ ε m J N B k l u).expect L F) =
      ∑ l, studyMass L τ Δ m J N k l *
        ∑ u, studyMass L (τ-Δ) Δ m J N k u *
          F (fun t => confidenceInterval ε (medianCurve τ Δ m J N B k l t)
            (medianCurve (τ-Δ) Δ m J N B k u t)) := by
  let unopt (ys : List (Option (ℝ→ℝ))) : List (ℝ→ℝ) := ys.map (fun R => R.getD (fun _ => 0))
  let G (xs ys : List (ℝ→ℝ)) : ℝ := F (intervalFold ε xs ys)
  have h (l u : Fin k→Schedule T J N) :
      (twoBracketQuery τ Δ ε m J N B k l u).expect L F =
        (studyQuery τ Δ m J N B k l).expect L
          (fun a => (studyQuery (τ-Δ) Δ m J N B k u).expect L (fun b => G (unopt a) (unopt b))) := by
    simp only [twoBracketQuery,Query.expect_bind,Query.expect,G,unopt]
    unfold intervalFold
    simp only [List.map_map,Function.comp_apply,confidenceInterval]
    rfl
  simp only [h,sum_map_expect L]
  have hU (a : List (ℝ→ℝ)) :
      (∑ u : Fin k→Schedule T J N, actualStudyWeight J N k u *
        (studyQuery (τ-Δ) Δ m J N B k u).expect L (fun b => G a (unopt b))) =
        ∑ u,studyMass L (τ-Δ) Δ m J N k u *
          G a (List.ofFn (fun j => reportedCurve (τ-Δ) Δ m J N B (u j))) :=
    randomizedStudy_law L (τ-Δ) Δ m J N B k (G a)
  simp only [hU]
  have hL := randomizedStudy_law L τ Δ m J N B k
    (fun a => ∑ u,studyMass L (τ-Δ) Δ m J N k u * G a (List.ofFn (fun j =>
      reportedCurve (τ-Δ) Δ m J N B (u j))))
  exact hL.trans (by
    simp only [G,medianCurve]
    unfold intervalFold
    simp only [List.map_ofFn,Function.comp_apply]
    rfl)

theorem two_protocol_hard_cap (L : QueryLaw T SignedPair) (τ Δ ε q : ℝ)
    (m J N B k : ℕ) (hd : 0<Δ) (he : 0<ε) (hm : 0<m) (hN : 0<N) (hB : 0<B) (hk : 0<k)
    (hscale : 1≤(m:ℝ)*Δ)
    (hvar : 15863955456 ≤ (N:ℝ)*ε^2)
    (hcost : 8*(N:ℝ)*(3*(m:ℝ)+2*(m:ℝ)^2*q)≤(B:ℝ))
    (hbias : 4/(2:ℝ)^J≤ε/8) (hq : panelMean (jointDiscord L)≤q) :
    (∀ (l u : Fin k→Schedule T J N) (oracle : ℕ→T→SignedPair) (i : ℕ),
       ((twoBracketQuery τ Δ ε m J N B k l u).run oracle i).1≤2*k*B) ∧
    (∑ l : Fin k→Schedule T J N, actualStudyWeight J N k l *
      ∑ u : Fin k→Schedule T J N, actualStudyWeight J N k u *
        (twoBracketQuery τ Δ ε m J N B k l u).expect L (fun I =>
        if ∃ t : ℝ,(0≤t ∧ t≤1) ∧
          ¬((I t).1≤targetProfile L τ t ∧ targetProfile L τ t≤(I t).2 ∧ (I t).2-(I t).1≤thresholdBand L τ Δ t+ε)
        then 1 else 0)) ≤ 2*(7/8:ℝ)^k := by
  refine ⟨twoBracketQuery_capped τ Δ ε m J N B k,?_⟩
  rw [actual_band_law]
  have H := finite_panel_uniform_band L τ Δ ε q m J N B k hd he hm hN hB hk hscale hvar hcost hbias hq
  dsimp only at H
  rw [Fintype.sum_prod_type] at H
  simpa only [Finset.mul_sum,mul_assoc] using H

end UniformPolicy
#print axioms UniformPolicy.two_protocol_hard_cap
