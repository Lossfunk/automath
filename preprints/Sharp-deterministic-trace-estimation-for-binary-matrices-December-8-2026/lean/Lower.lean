import TensorBase
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace BinaryTrace

@[reducible] def Factors : ℕ → Type
  | 0 => Unit
  | q+1 => (ℝ×ℝ)×Factors q

def productVec : {q : ℕ} → Factors q → Vec ℝ q
  | 0,_ => (1:ℝ)
  | q+1,x => (scale x.1.1 (productVec x.2),scale x.1.2 (productVec x.2))

def scaleM (a : ℝ) : {q : ℕ} → Mat ℝ q → Mat ℝ q
  | 0,A => a*A
  | q+1,A => ((scaleM a A.1.1,scaleM a A.1.2),(scaleM a A.2.1,scaleM a A.2.2))

def rankProduct : {q : ℕ} → Factors q → Mat ℝ q
  | 0,_ => (1:ℝ)
  | q+1,u =>
    let a := u.1.1
    let b := u.1.2
    let m := rankProduct u.2
    ((scaleM (a*a) m,scaleM (a*b) m),(scaleM (b*a) m,scaleM (b*b) m))

lemma standing_scaleM (a : ℝ) : ∀ {q} (A : Mat ℝ q), standing A → standing (scaleM a A) := by
  intro q; induction q with
  | zero => simp [standing]
  | succ q ih =>
    intro A h
    obtain ⟨h1,h2,h3⟩ := h
    exact ⟨ih _ h1,ih _ h2,congrArg (scaleM a) h3⟩

theorem standing_rankProduct : ∀ {q} (u : Factors q), standing (rankProduct u) := by
  intro q; induction q with
  | zero => simp [standing]
  | succ q ih =>
    intro u
    exact ⟨standing_scaleM _ _ (ih u.2),standing_scaleM _ _ (ih u.2),
      congrArg (fun a=>scaleM a (rankProduct u.2)) (mul_comm _ _)⟩

lemma scale_mul (a b : ℝ) : ∀ {q} (v : Vec ℝ q),
    scale a (scale b v)=scale (a*b) v := by
  intro q; induction q with
  | zero => intro v; change a*(b*v) = a*b*v; ring
  | succ q ih => intro v; simp [scale,ih]

lemma scale_sum (a b : ℝ) : ∀ {q} (v : Vec ℝ q),
    addV (scale a v) (scale b v)=scale (a+b) v := by
  intro q; induction q with
  | zero => intro v; exact (add_mul a b v).symm
  | succ q ih => intro v; simp [scale,addV,ih]

lemma scale_zero : ∀ {q} (v : Vec ℝ q), scale 0 v=zeroV ℝ q := by
  intro q; induction q with
  | zero => intro v; exact zero_mul v
  | succ q ih => intro v; simp [scale,zeroV,ih]

lemma mv_scaleM (a : ℝ) : ∀ {q} (A : Mat ℝ q) (v : Vec ℝ q),
    mv (scaleM a A) v=scale a (mv A v) := by
  intro q; induction q with
  | zero => intro A v; change a*A*v = a*(A*v); ring
  | succ q ih => intro A v; simp [mv,scaleM,scale,ih,scale_addV]

lemma mv_rankProduct : ∀ {q} (u : Factors q) (x : Vec ℝ q),
    mv (rankProduct u) x=scale (dot (productVec u) x) (productVec u) := by
  intro q; induction q with
  | zero => intro u x; simp [rankProduct,productVec,mv,dot,scale]
  | succ q ih =>
    intro u x
    simp only [rankProduct,productVec,mv,mv_scaleM,ih,dot,dot_scale_left,scale_mul,scale_sum]
    simp only [scale,scale_mul]
    congr 1 <;> congr 1 <;> ring

lemma dot_sym : ∀ {q} (u v : Vec ℝ q), dot u v=dot v u := by
  intro q; induction q with
  | zero => intro u v; exact mul_comm u v
  | succ q ih => intro u v; simp [dot,ih u.1 v.1,ih u.2 v.2]

theorem rankProduct_psd {q : ℕ} (u : Factors q) (x : Vec ℝ q) :
    0≤quad (rankProduct u) x := by
  simp only [quad,mv_rankProduct,dot_scale_right]
  rw [dot_sym x (productVec u)]
  exact mul_self_nonneg _

lemma trace_scaleM (a : ℝ) : ∀ {q} (A : Mat ℝ q), trace (scaleM a A)=a*trace A := by
  intro q; induction q with
  | zero => intro A; rfl
  | succ q ih => intro A; simp [scaleM,trace,ih,mul_add]

def nonvanishing : {q : ℕ} → Factors q → Prop
  | 0,_ => True
  | q+1,u => u.1≠((0:ℝ),(0:ℝ)) ∧ nonvanishing u.2

lemma positive_trace_rankProduct : ∀ {q} (u : Factors q), nonvanishing u → 0<trace (rankProduct u) := by
  intro q; induction q with
  | zero => intro u _; simp [rankProduct,trace]
  | succ q ih =>
    intro u h
    obtain ⟨h1,h2⟩ := h
    have hp := ih u.2 h2
    have hn : 0<u.1.1*u.1.1+u.1.2*u.1.2 := by
      by_contra! hbad
      have ha : u.1.1=0 := by nlinarith [sq_nonneg u.1.2]
      have hb : u.1.2=0 := by nlinarith [sq_nonneg u.1.1]
      exact h1 (Prod.ext ha hb)
    simp only [rankProduct,trace,trace_scaleM]
    rw [← add_mul]
    exact mul_pos hn hp

noncomputable def perp (v : ℝ×ℝ) : ℝ×ℝ :=
  if v=(0,0) then (1,0) else (-v.2,v.1)

lemma perp_nonzero (v : ℝ×ℝ) : perp v≠(0,0) := by
  unfold perp
  split
  · norm_num
  · rename_i h
    intro he
    have hi := congrArg Prod.fst he
    have hh := congrArg Prod.snd he
    simp only [Prod.fst,Prod.snd,neg_eq_zero] at hi hh
    exact h (Prod.ext hh hi)

lemma perp_dot_zero (v : ℝ×ℝ) : (perp v).1*v.1+(perp v).2*v.2=0 := by
  unfold perp
  split
  · rename_i h; simp [h]
  · ring

lemma dot_product_rec {q : ℕ} (u v : Factors (q+1)) :
    dot (productVec u) (productVec v)=
      (u.1.1*v.1.1+u.1.2*v.1.2)*dot (productVec u.2) (productVec v.2) := by
  simp only [productVec,dot,dot_scale_left,dot_scale_right]
  ring

/-- An adversary can reserve a different local factor to kill each probe. -/
theorem annihilate {q : ℕ} (xs : List (Factors q)) (h : xs.length≤q) :
    ∃ u : Factors q, nonvanishing u ∧
      ∀ x∈xs, dot (productVec u) (productVec x)=0 := by
  induction q with
  | zero =>
    have hs : xs=[] := by simpa using h
    subst xs; exact ⟨(),trivial,by simp⟩
  | succ q ih =>
    cases xs with
    | nil =>
      obtain ⟨u,hn,_⟩ := ih [] (by simp)
      have hf : ((1:ℝ),(0:ℝ))≠(0,0) := by norm_num
      exact ⟨((1,0),u),⟨hf,hn⟩,by simp⟩
    | cons x xs =>
      obtain ⟨u,hn,hu⟩ := ih (xs.map Prod.snd) (by simpa using h)
      refine ⟨(perp x.1,u),⟨perp_nonzero _,hn⟩,?_⟩
      intro a ha
      rw [dot_product_rec]
      rcases List.mem_cons.mp ha with e|he
      · subst a
        change ((perp x.1).1*x.1.1+(perp x.1).2*x.1.2)*_ = 0
        rw [perp_dot_zero,zero_mul]
      · have hh := hu a.2 (List.mem_map.mpr ⟨a,he,rfl⟩)
        change _*dot (productVec u) (productVec a.2)=0
        rw [hh,mul_zero]

/-- Deadline of an adversary's transcript is valid for any adaptive
deterministic decision program, not just a predetermined query list. -/
inductive Procedure (q : ℕ) : ℕ→Type
  | out {m} : ℝ → Procedure q m
  | ask {m} : Factors q → (Vec ℝ q → Procedure q m) → Procedure q (m+1)

def run {q : ℕ} (reply : Factors q→Vec ℝ q) : {m : ℕ} → Procedure q m → ℝ
  | _, .out z => z
  | _, .ask x next => run reply (next (reply x))

def zeroPath {q : ℕ} : {m : ℕ} → Procedure q m → List (Factors q)
  | _, .out _ => []
  | _, .ask x next => x :: zeroPath (next (zeroV ℝ q))

lemma zeroPath_le {q : ℕ} : ∀ {m} (p : Procedure q m), (zeroPath p).length≤m := by
  intro m; induction m with
  | zero => intro p; cases p; simp [zeroPath]
  | succ m ih =>
    intro p
    cases p with
    | out _ => simp [zeroPath]
    | ask x next => simpa [zeroPath] using ih (next (zeroV ℝ q))

lemma same_zero_answers {q : ℕ} (reply : Factors q→Vec ℝ q) :
    ∀ {m} (p : Procedure q m),
      (∀ x ∈ zeroPath p, reply x=zeroV ℝ q) →
      run reply p=run (fun _=>zeroV ℝ q) p := by
  intro m
  induction m with
  | zero => intro p _; cases p; rfl
  | succ m ih =>
    intro p h; cases p with
    | out _ => rfl
    | ask x next =>
      have hx := h x (by simp [zeroPath])
      simp only [run,hx]
      exact ih _ (fun y hy=>h y (List.mem_cons_of_mem _ hy))

theorem adaptive_lower {q m : ℕ} (p : Procedure q m) (hm : m≤q) :
    ∃ A : Mat ℝ q, standing A ∧ (∀ x, 0≤quad A x) ∧
      0<trace A ∧ run (fun x=>mv A (productVec x)) p=run (fun _=>zeroV ℝ q) p := by
  obtain ⟨u,hu,hzero⟩ := annihilate (zeroPath p) ((zeroPath_le p).trans hm)
  refine ⟨rankProduct u,standing_rankProduct u,rankProduct_psd u,
    positive_trace_rankProduct u hu,?_⟩
  apply same_zero_answers
  intro x hx
  rw [mv_rankProduct,hzero x hx,scale_zero]


def zeroM : (q : ℕ) → Mat ℝ q
  | 0 => (0:ℝ)
  | q+1 => ((zeroM q,zeroM q),(zeroM q,zeroM q))

lemma dot_zero_right : ∀ {q} (x : Vec ℝ q), dot x (zeroV ℝ q)=0 := by
  intro q; induction q with
  | zero => intro x; exact mul_zero x
  | succ q ih => intro x; simp [dot,zeroV,ih]

lemma addV_zero : ∀ q, addV (zeroV ℝ q) (zeroV ℝ q)=zeroV ℝ q := by
  intro q; induction q with
  | zero => change (0:ℝ)+0=0; ring
  | succ q ih => simp [addV,zeroV,ih]

lemma zeroM_answer : ∀ {q} (x : Vec ℝ q), mv (zeroM q) x=zeroV ℝ q := by
  intro q; induction q with
  | zero => intro x; exact zero_mul x
  | succ q ih => intro x; simp [mv,zeroM,zeroV,ih,addV_zero]

lemma zeroM_trace : ∀ q, trace (zeroM q)=0 := by
  intro q; induction q with
  | zero => rfl
  | succ q ih => simp [trace,zeroM,ih]

lemma zeroM_standing : ∀ q, standing (zeroM q) := by
  intro q; induction q with
  | zero => trivial
  | succ q ih => exact ⟨ih,ih,rfl⟩

/-- Even relative error strictly below 100% needs q+1 product probes for
deterministic procedures. Full oracle-vector answers are permitted. -/
theorem no_deterministic_relative {q m : ℕ} (p : Procedure q m) (hm : m≤q) (ε : ℝ) (he : ε<1) :
    ¬ ∀ A : Mat ℝ q, standing A → (∀ x, 0≤quad A x) →
      |run (fun x=>mv A (productVec x)) p - trace A|≤ε*trace A := by
  intro h
  have hz := h (zeroM q) (zeroM_standing q) (by intro x; simp [quad,zeroM_answer,dot_zero_right])
  simp only [zeroM_answer,zeroM_trace,sub_zero,mul_zero,abs_nonpos_iff] at hz
  obtain ⟨A,hA,hP,ht,hr⟩ := adaptive_lower p hm
  have hh := h A hA hP
  rw [hr,hz,zero_sub,abs_neg,abs_of_pos ht] at hh
  exact (not_lt_of_ge hh) (by simpa using mul_lt_mul_of_pos_right he ht)

#print axioms no_deterministic_relative
#print axioms adaptive_lower
end BinaryTrace
