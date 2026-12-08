import Lower

namespace BinaryTrace
def addM : {q : ℕ} → Mat ℝ q → Mat ℝ q → Mat ℝ q
  | 0,A,B => A+B
  | _+1,A,B => ((addM A.1.1 B.1.1,addM A.1.2 B.1.2),
      (addM A.2.1 B.2.1,addM A.2.2 B.2.2))

def eye : (q : ℕ) → Mat ℝ q
  | 0 => (1:ℝ)
  | q+1 => ((eye q,zeroM q),(zeroM q,eye q))

lemma addV_right_zero : ∀ {q} (x : Vec ℝ q), addV x (zeroV ℝ q)=x := by
  intro q; induction q with
  | zero => intro x; exact add_zero x
  | succ q ih => intro x; simp [addV,zeroV,ih]

lemma addV_comm : ∀ {q} (x y : Vec ℝ q), addV x y=addV y x := by
  intro q; induction q with
  | zero => intro x y; exact add_comm x y
  | succ q ih => intro x y; simp [addV,ih x.1 y.1,ih x.2 y.2]

lemma addV_exchange : ∀ {q} (a b c d : Vec ℝ q),
    addV (addV a b) (addV c d)= addV (addV a c) (addV b d) := by
  intro q; induction q with
  | zero => intro a b c d; exact add_add_add_comm a b c d
  | succ q ih => intro a b c d; simp [addV,ih]

lemma mv_addM : ∀ {q} (A B : Mat ℝ q) (x : Vec ℝ q),
    mv (addM A B) x=addV (mv A x) (mv B x) := by
  intro q; induction q with
  | zero => intro A B x; exact add_mul A B x
  | succ q ih => intro A B x; simp [mv,addM,addV,ih,addV_exchange]

lemma trace_addM : ∀ {q} (A B : Mat ℝ q), trace (addM A B)=trace A+trace B := by
  intro q; induction q with
  | zero => intro A B; rfl
  | succ q ih => intro A B; simp [addM,trace,ih,add_add_add_comm]

lemma standing_addM : ∀ {q} (A B : Mat ℝ q), standing A → standing B →
    standing (addM A B) := by
  intro q; induction q with
  | zero => simp [standing]
  | succ q ih =>
    intro A B ha hb
    obtain ⟨ha1,ha2,ha3⟩ := ha
    obtain ⟨hb1,hb2,hb3⟩ := hb
    exact ⟨ih _ _ ha1 hb1,ih _ _ ha2 hb2,congrArg₂ addM ha3 hb3⟩

lemma standing_eye : ∀ q, standing (eye q) := by
  intro q; induction q with
  | zero => trivial
  | succ q ih => exact ⟨ih,ih,rfl⟩

lemma mv_eye : ∀ {q} (x : Vec ℝ q), mv (eye q) x=x := by
  intro q; induction q with
  | zero => intro x; exact one_mul x
  | succ q ih =>
    intro x
    simp only [mv,eye,ih,zeroM_answer,addV_right_zero]
    rw [addV_comm (zeroV ℝ q) x.2,addV_right_zero]

lemma trace_eye : ∀ q, trace (eye q)=(2:ℝ)^q := by
  intro q; induction q with
  | zero => rfl
  | succ q ih => simp [trace,eye,ih,pow_succ,mul_two]

lemma dot_self_pos : ∀ {q} (x : Vec ℝ q), x≠zeroV ℝ q → 0<dot x x := by
  intro q; induction q with
  | zero =>
    intro x hx
    exact mul_self_pos.mpr hx
  | succ q ih =>
    intro x hx
    have hnon : ∀ x : Vec ℝ q, 0≤dot x x := by
      intro x
      by_cases hx : x=zeroV ℝ q
      · rw [hx,dot_zero_right]
      · exact (ih x hx).le
    have h : x.1≠zeroV ℝ q ∨ x.2≠zeroV ℝ q := by
      by_contra! h
      exact hx (Prod.ext h.1 h.2)
    unfold dot
    rcases h with h|h
    · exact add_pos_of_pos_of_nonneg (ih _ h) (hnon _)
    · exact add_pos_of_nonneg_of_pos (hnon _) (ih _ h)

def path {q : ℕ} (reply : Factors q→Vec ℝ q) : {m : ℕ} → Procedure q m → List (Factors q)
  | _, .out _ => []
  | _, .ask x next => x :: path reply (next (reply x))

lemma path_le {q : ℕ} (reply : Factors q→Vec ℝ q) :
    ∀ {m} (p : Procedure q m), (path reply p).length≤m := by
  intro m; induction m with
  | zero => intro p; cases p; simp [path]
  | succ m ih =>
    intro p; cases p with
    | out _ => simp [path]
    | ask x next => simpa [path] using ih (next (reply x))

lemma same_path_answers {q : ℕ} (r₀ r₁ : Factors q→Vec ℝ q) :
    ∀ {m} (p : Procedure q m), (∀ x∈path r₀ p, r₁ x=r₀ x) → run r₁ p=run r₀ p := by
  intro m; induction m with
  | zero => intro p _; cases p; rfl
  | succ m ih =>
    intro p h; cases p with
    | out _ => rfl
    | ask x next =>
      have hx := h x (by simp [path])
      simp only [run,hx]
      exact ih _ (fun u hu=>h u (List.mem_cons_of_mem _ hu))


def transM : {q : ℕ} → Mat ℝ q → Mat ℝ q
  | 0,A => A
  | _+1,A => ((transM A.1.1,transM A.2.1),(transM A.1.2,transM A.2.2))

lemma trans_scaleM (a : ℝ) : ∀ {q} (A : Mat ℝ q),
    transM (scaleM a A)=scaleM a (transM A) := by
  intro q; induction q with
  | zero => intro A; rfl
  | succ q ih => intro A; simp [transM,scaleM,ih]

lemma trans_zeroM : ∀ q, transM (zeroM q)=zeroM q := by
  intro q; induction q with
  | zero => rfl
  | succ q ih => simp [zeroM,transM,ih]

lemma trans_eye : ∀ q, transM (eye q)=eye q := by
  intro q; induction q with
  | zero => rfl
  | succ q ih => simp [eye,transM,ih,trans_zeroM]

lemma trans_rankProduct : ∀ {q} (u : Factors q), transM (rankProduct u)=rankProduct u := by
  intro q; induction q with
  | zero => intro u; rfl
  | succ q ih =>
    intro u
    simp only [rankProduct,transM,trans_scaleM,ih]
    rw [mul_comm u.1.2 u.1.1]

lemma trans_addM : ∀ {q} (A B : Mat ℝ q), transM (addM A B)=addM (transM A) (transM B) := by
  intro q; induction q with
  | zero => intro A B; rfl
  | succ q ih => intro A B; simp [transM,addM,ih]

lemma scale_zeroV (a : ℝ) : ∀ q, scale a (zeroV ℝ q)=zeroV ℝ q := by
  intro q; induction q with
  | zero => exact mul_zero a
  | succ q ih => simp [scale,zeroV,ih]

/-- The hard pair can be full rank: identity and a product-rank-one update,
with an arbitrarily large prescribed trace gap. -/
theorem positive_ambiguous_pair {q m : ℕ} (p : Procedure q m) (hm : m≤q) (g : ℝ) (hg : 0<g) :
    ∃ A : Mat ℝ q, standing A ∧ transM A=A ∧ (∀ x≠zeroV ℝ q, 0<quad A x) ∧
      trace A=(2:ℝ)^q+g ∧
      run (fun x=>mv A (productVec x)) p=run (fun x=>productVec x) p := by
  obtain ⟨u,hu,hzero⟩ := annihilate (path (fun x=>productVec x) p) ((path_le _ p).trans hm)
  have htr := positive_trace_rankProduct u hu
  let a := g/trace (rankProduct u)
  let D := scaleM a (rankProduct u)
  let A := addM (eye q) D
  have ha : 0<a := div_pos hg htr
  refine ⟨A,standing_addM _ _ (standing_eye q) (standing_scaleM _ _ (standing_rankProduct u)),?_,?_,?_,?_⟩
  · simp [A,D,trans_addM,trans_eye,trans_scaleM,trans_rankProduct]
  · intro x hx
    have hn := dot_self_pos x hx
    have hd := rankProduct_psd u x
    have hnon := mul_nonneg ha.le hd
    change 0<quad (addM (eye q) (scaleM a (rankProduct u))) x
    simpa only [quad,mv_addM,mv_eye,mv_scaleM,dot_addV,dot_scale_right] using add_pos_of_pos_of_nonneg hn hnon
  · have he : a*trace (rankProduct u)=g := div_mul_cancel₀ _ htr.ne'
    simp [A,D,trace_addM,trace_eye,trace_scaleM,he]
  · apply same_path_answers
    intro x hx
    change mv (addM (eye q) (scaleM a (rankProduct u))) (productVec x)=productVec x
    rw [mv_addM,mv_eye,mv_scaleM,mv_rankProduct,hzero x hx,scale_zero]
    rw [scale_zeroV,addV_right_zero]

theorem no_relative_even_positive {q m : ℕ} (p : Procedure q m) (hm : m≤q)
    (ε : ℝ) (hε : 0≤ε) (hlt : ε<1) :
    ¬ ∀ A : Mat ℝ q, standing A → transM A=A →
      (∀ x≠zeroV ℝ q, 0<quad A x) →
      |run (fun x=>mv A (productVec x)) p-trace A|≤ε*trace A := by
  intro h
  let N := (2:ℝ)^q
  let g := 1+2*ε*N/(1-ε)
  have he : 0<1-ε := by linarith
  have hN : 0<N := by dsimp [N]; positivity
  have hq : 0≤2*ε*N := by positivity
  have hg : 0<g := by dsimp [g]; have h := div_nonneg hq he.le; linarith
  have hs : (1-ε)*g>2*ε*N := by
    have hd := div_mul_cancel₀ (2*ε*N) he.ne'
    dsimp [g]
    nlinarith only [he,hd]
  have hI := h (eye q) (standing_eye q) (trans_eye q)
    (by intro x hx; simpa only [quad,mv_eye] using dot_self_pos x hx)
  simp only [mv_eye,trace_eye] at hI
  obtain ⟨A,hA,hA',hP,hT,hR⟩ := positive_ambiguous_pair p hm g hg
  have ha := h A hA hA' hP
  rw [hT,hR] at ha
  have hu := (abs_le.mp hI).2
  have hv := (abs_le.mp ha).1
  dsimp [N] at hs
  nlinarith only [hu,hv,hs]

#print axioms no_relative_even_positive
#print axioms positive_ambiguous_pair
end BinaryTrace
