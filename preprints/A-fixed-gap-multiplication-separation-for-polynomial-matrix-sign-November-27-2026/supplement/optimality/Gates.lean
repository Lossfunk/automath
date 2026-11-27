import Invariants
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Archimedean

open Polynomial
namespace MatrixSign.Optimality
noncomputable section
set_option maxHeartbeats 1500000

local instance : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n:ℝ)) Nat.cast_injective

/-- Affine combinations of the input and the available product registers. -/
def AffineRegisters : List RP → RP → Prop
  | [], p => p.natDegree ≤ 1
  | q :: qs, p => ∃ c : ℝ, ∃ l : RP, AffineRegisters qs l ∧ p = C c*q+l

/-- Each successive register is one product of two affine combinations. -/
inductive Registers : ℕ → List RP → Prop where
  | nil : Registers 0 []
  | gate {n qs} {f g : RP} : Registers n qs → AffineRegisters qs f → AffineRegisters qs g →
      Registers (n+1) (f*g :: qs)

def ProductBudget (n : ℕ) (p : RP) : Prop :=
  ∃ qs, Registers n qs ∧ AffineRegisters qs p

lemma add_bound {p q : RP} {n : ℕ} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    (p+q).natDegree ≤ n := (natDegree_add_le _ _).trans (max_le hp hq)

lemma sub_bound {p q : RP} {n : ℕ} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    (p-q).natDegree ≤ n := (natDegree_sub_le _ _).trans (max_le hp hq)

lemma affine_degree {qs : List RP} {p : RP} {n : ℕ} (hn : 1 ≤ n)
    (hqs : ∀ q ∈ qs, q.natDegree ≤ n) (hp : AffineRegisters qs p) : p.natDegree ≤ n := by
  induction qs generalizing p with
  | nil => exact (show p.natDegree ≤ 1 from hp).trans hn
  | cons q qs ih =>
    obtain ⟨c,l,hl,rfl⟩ := hp
    exact add_bound ((natDegree_C_mul_le _ _).trans (hqs q (by simp)))
      (ih (fun x hx => hqs x (by simp [hx])) hl)

lemma regs_bound {s : List RP} {k : ℕ} (h : Registers k s) :
    ∀ q ∈ s, q.natDegree ≤ 2^k := by
  induction h with
  | nil => simp
  | @gate n qs f g h₁ hf hg ih =>
    have hpos : 1 ≤ 2^n := by exact Nat.succ_le_of_lt (by positivity : 0 < 2^n)
    have hdf := affine_degree hpos ih hf
    have hdg := affine_degree hpos ih hg
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact natDegree_mul_le.trans (by rw [pow_succ]; omega)
    · have := ih q hq
      rw [pow_succ]
      omega

lemma product_bound {k : ℕ} {p : RP} (h : ProductBudget k p) :
    p.natDegree ≤ 2^k := by
  obtain ⟨qs,hq,hp⟩ := h
  exact affine_degree (show 1 ≤ 2^k by exact Nat.succ_le_of_lt (by positivity : 0 < 2^k))
    (regs_bound hq) hp

lemma regScale {qs : List RP} {p : RP} (hp : AffineRegisters qs p) (a : ℝ) :
    AffineRegisters qs (C a*p) := by
  induction qs generalizing p with
  | nil => exact (natDegree_C_mul_le _ _).trans hp
  | cons q qs ih =>
    obtain ⟨c,l,hl,rfl⟩ := hp
    exact ⟨a*c,C a*l,ih hl,by rw [mul_add, ← mul_assoc, C_mul]⟩

lemma regOffset {qs : List RP} {p : RP} (hp : AffineRegisters qs p) (a : ℝ) :
    AffineRegisters qs (p+C a) := by
  induction qs generalizing p with
  | nil => exact add_bound hp (by simp)
  | cons q qs ih =>
    obtain ⟨c,l,hl,rfl⟩ := hp
    exact ⟨c,l+C a,ih hl,by ring⟩

lemma regReflect {qs : List RP} {p : RP} (hp : AffineRegisters qs p) :
    AffineRegisters (qs.map (fun q => q.comp (1-X))) (p.comp (1-X)) := by
  have h1 : (1-X : RP).natDegree ≤ 1 := sub_bound (by simp) (by simp)
  induction qs generalizing p with
  | nil => exact natDegree_comp_le.trans (Nat.mul_le_mul hp h1)
  | cons q qs ih =>
    obtain ⟨c,l,hl,rfl⟩ := hp
    refine ⟨c,l.comp (1-X),ih hl,?_⟩
    simp [add_comp,mul_comp]

lemma reflectBudget {k : ℕ} {p : RP} (hp : ProductBudget k p) :
    ProductBudget k (C (p.eval 1) - p.comp (1-X)) := by
  obtain ⟨qs,hq,hr⟩ := hp
  have hR : Registers k (qs.map (fun q => q.comp (1-X))) := by
    clear hr
    induction hq with
    | nil => exact Registers.nil
    | @gate n qs f g h₁ hf hg ih =>
      simpa only [List.map_cons,mul_comp] using Registers.gate ih (regReflect hf) (regReflect hg)
  refine ⟨_,hR,?_⟩
  simpa only [C_neg,C_1,neg_one_mul,sub_eq_neg_add] using regOffset (regScale (regReflect hr) (-1)) (p.eval 1)

lemma scaleBudget {k : ℕ} {p : RP} (hp : ProductBudget k p) (c : ℝ) :
    ProductBudget k (C c*p) := by
  obtain ⟨qs,hq,hr⟩ := hp
  exact ⟨qs,hq,regScale hr c⟩

private def Shape (w : ℝ) (q : RP) : Prop :=
  q.natDegree ≤ 4 ∧ q.coeff 3 = w*q.coeff 4

private lemma shape_add {w : ℝ} {p q : RP} (hp : Shape w p) (hq : Shape w q) :
    Shape w (p+q) := by
  refine ⟨add_bound hp.1 hq.1,?_⟩
  rw [coeff_add, coeff_add, hp.2,hq.2]
  ring
private lemma shape_scale {w : ℝ} {p : RP} (hp : Shape w p) (a : ℝ) :
    Shape w (C a*p) := by
  refine ⟨(natDegree_C_mul_le _ _).trans hp.1,?_⟩
  rw [coeff_C_mul, coeff_C_mul,hp.2]
  ring
private lemma shape_of_low {w : ℝ} {p : RP} (hp : p.natDegree ≤ 2) : Shape w p := by
  refine ⟨hp.trans (by decide),?_⟩
  rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < 3 by omega),
    coeff_eq_zero_of_natDegree_lt (show p.natDegree < 4 by omega),mul_zero]

private lemma lift_shape {w : ℝ} {q q1 p : RP} (h1 : q1.natDegree ≤ 2) (hq : Shape w q)
    (hp : AffineRegisters [q,q1] p) : Shape w p := by
  obtain ⟨c,l,hl,rfl⟩ := hp
  exact shape_add (shape_scale hq c)
    (shape_of_low (affine_degree (n := 2) (by decide) (by simp [h1]) hl))

private lemma top_glue {q l : RP} {a : ℝ} {n : ℕ} (hq : q.natDegree = n) (hl : l.natDegree < n) (ha : a ≠ 0) :
    (C a*q+l).natDegree = n := by
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul_of_isUnit ha.isUnit, hq]
  rwa [natDegree_C_mul_of_isUnit ha.isUnit,hq]

private lemma topCoeff {p q l : RP} {a : ℝ} {n : ℕ} (heq : p = C a*q+l)
    (hl : l.natDegree < n) : p.coeff n = a*q.coeff n := by
  rw [heq,coeff_add,coeff_C_mul,coeff_eq_zero_of_natDegree_lt hl,add_zero]

private lemma coeff_at_ne_zero {p : RP} {n : ℕ} (h : p.natDegree = n) (hn : 0 < n) :
    p.coeff n ≠ 0 := by
  rw [← h, coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (by intro hh; simp [hh] at h; omega)

private lemma product_subleading {f g : RP} {n : ℕ} (hf : f.natDegree = n)
    (hg : g.natDegree = n) (hn : 0 < n) (u : ℝ)
    (hfi : f.coeff (n-1) = u*f.coeff n) (hgi : g.coeff (n-1) = u*g.coeff n) :
    (f*g).coeff (2*n-1) = 2*u*(f*g).coeff (2*n) := by
  have hF := coeff_at_ne_zero hf hn
  have hG := coeff_at_ne_zero hg hn
  let F := C (f.coeff n)⁻¹*f
  let G := C (g.coeff n)⁻¹*g
  have hFd : F.natDegree = n := (natDegree_C_mul_of_isUnit (inv_ne_zero hF).isUnit _).trans hf
  have hGd : G.natDegree = n := (natDegree_C_mul_of_isUnit (inv_ne_zero hG).isUnit _).trans hg
  have hFm : F.Monic := by unfold Monic leadingCoeff; rw [hFd]; dsimp [F]; rw [coeff_C_mul]; field_simp
  have hGm : G.Monic := by unfold Monic leadingCoeff; rw [hGd]; dsimp [G]; rw [coeff_C_mul]; field_simp
  have hprod : (F*G).natDegree = 2*n := by rw [natDegree_mul hFm.ne_zero hGm.ne_zero,hFd,hGd]; omega
  have hnext := hFm.nextCoeff_mul hGm
  unfold nextCoeff at hnext
  rw [hprod,hFd,hGd] at hnext
  have hnormal : F*G = C ((f.coeff n)⁻¹*(g.coeff n)⁻¹)*(f*g) := by dsimp [F,G]; rw [C_mul]; ring
  rw [hnormal,coeff_C_mul] at hnext
  dsimp [F,G] at hnext
  rw [coeff_C_mul,coeff_C_mul,hfi,hgi] at hnext
  have ht : (f*g).coeff (2*n) = f.coeff n*g.coeff n := by
    have hd := natDegree_mul (show f ≠ 0 by intro h; simp [h] at hF) (show g ≠ 0 by intro h; simp [h] at hG)
    rw [hf,hg, ← two_mul] at hd
    rw [← hd, coeff_natDegree,leadingCoeff_mul,leadingCoeff,hf,leadingCoeff,hg]
  rw [ht]
  field_simp at hnext ⊢
  simp only [if_neg hn.ne'] at hnext
  linear_combination hnext

private lemma glue_shape {q g : RP} {w : ℝ} (h : Shape w q) (hg : Shape w g) (a : ℝ) :
    Shape w (C a*q+g) := shape_add (shape_scale h a) hg

/-- A degree at least 15 forces the maximal pivots and a difference of squares. -/
theorem normal_form_of_budget {p : RP} (hp : ProductBudget 4 p)
    (hhigh : 15 ≤ p.natDegree) : ∃ z : ℝ, z ≠ 0 ∧ (C z*p).coeff 16 = 1 ∧ Nonempty (NormalForm (C z*p)) := by
  obtain ⟨qs,hq,ho⟩ := hp
  cases hq with
  | @gate _ qs f4 g4 hq hf4 hg4 =>
    cases hq with
    | @gate _ qs f3 g3 hq hf3 hg3 =>
      cases hq with
      | @gate _ qs f2 g2 hq hf2 hg2 =>
        cases hq with
        | @gate _ qs f1 g1 hq hf1 hg1 =>
          cases hq
          -- Name the actual register values.
          set q1 := f1*g1
          set q2 := f2*g2
          set q3 := f3*g3
          set q4 := f4*g4
          change AffineRegisters [q4,q3,q2,q1] p at ho
          change AffineRegisters [q3,q2,q1] f4 at hf4
          change AffineRegisters [q3,q2,q1] g4 at hg4
          change AffineRegisters [q2,q1] f3 at hf3
          change AffineRegisters [q2,q1] g3 at hg3
          change AffineRegisters [q1] f2 at hf2
          change AffineRegisters [q1] g2 at hg2
          have h1 : q1.natDegree ≤ 2 := natDegree_mul_le.trans (by have h' : f1.natDegree ≤ 1 := hf1; have h'' : g1.natDegree ≤ 1 := hg1; omega)
          have h2a := affine_degree (n := 2) (by decide) (by simp [h1]) hf2
          have h2b := affine_degree (n := 2) (by decide) (by simp [h1]) hg2
          have h2 : q2.natDegree ≤ 4 := natDegree_mul_le.trans (by omega)
          have h3a := affine_degree (n := 4) (by decide) (by simp [h1.trans (by decide : 2 ≤ 4),h2]) hf3
          have h3b := affine_degree (n := 4) (by decide) (by simp [h1.trans (by decide : 2 ≤ 4),h2]) hg3
          have h3 : q3.natDegree ≤ 8 := natDegree_mul_le.trans (by omega)
          have h₂ : q2.natDegree = 4 := by
            by_contra hh
            have h2' : q2.natDegree ≤ 3 := by omega
            have hd1 : q1.natDegree ≤ 3 := by omega
            have h3a' := affine_degree (n := 3) (by decide) (by simp [h2',hd1]) hf3
            have h3b' := affine_degree (n := 3) (by decide) (by simp [h2',hd1]) hg3
            have h3' : q3.natDegree ≤ 6 := natDegree_mul_le.trans (by omega)
            have h2'': q2.natDegree ≤ 6 := by omega
            have hi1 : q1.natDegree ≤ 6 := by omega
            have hf := affine_degree (n := 6) (by decide) (by simp [h3',h2'',hi1]) hf4
            have hg := affine_degree (n := 6) (by decide) (by simp [h3',h2'',hi1]) hg4
            have h4 : q4.natDegree ≤ 12 := natDegree_mul_le.trans (by omega)
            have hq1 : q1.natDegree ≤ 12 := by omega
            have hq2 : q2.natDegree ≤ 12 := by omega
            have hq3 : q3.natDegree ≤ 12 := by omega
            have hout := affine_degree (n := 12) (by decide) (by simp [h4,hq3,hq2,hq1]) ho
            omega
          have h₃ : q3.natDegree = 8 := by
            by_contra hh
            have h3' : q3.natDegree ≤ 7 := by omega
            have h2' : q2.natDegree ≤ 7 := by omega
            have h1' : q1.natDegree ≤ 7 := by omega
            have hf := affine_degree (n := 7) (by decide) (by simp [h3',h2',h1']) hf4
            have hg := affine_degree (n := 7) (by decide) (by simp [h3',h2',h1']) hg4
            have h4 : q4.natDegree ≤ 14 := natDegree_mul_le.trans (by omega)
            have hq1 : q1.natDegree ≤ 14 := by omega
            have hq2 : q2.natDegree ≤ 14 := by omega
            have hq3 : q3.natDegree ≤ 14 := by omega
            have hout := affine_degree (n := 14) (by decide) (by simp [h4,hq3,hq2,hq1]) ho
            omega
          let w := q2.coeff 3/q2.coeff 4
          have hshape : Shape w q2 := by
            refine ⟨h2,?_⟩
            dsimp [w]
            have hne := coeff_at_ne_zero h₂ (by decide)
            field_simp
          have hhF := lift_shape h1 hshape hf3
          have hhG := lift_shape h1 hshape hg3
          have hF : f3.natDegree = 4 := by have := natDegree_mul_le (p := f3) (q := g3); change q3.natDegree ≤ _ at this; omega
          have hG : g3.natDegree = 4 := by have := natDegree_mul_le (p := f3) (q := g3); change q3.natDegree ≤ _ at this; omega
          have hq37 : q3.coeff 7 = 2*w*q3.coeff 8 :=
            product_subleading hF hG (by decide) w hhF.2 hhG.2
          obtain ⟨a,l,hl,hf4⟩ := hf4
          obtain ⟨b,m,hm',hg4⟩ := hg4
          obtain ⟨c,o,ho,hp⟩ := ho
          obtain ⟨d,e,he,ho⟩ := ho
          have hl' := lift_shape h1 hshape hl
          have hm'' := lift_shape h1 hshape hm'
          have he' := lift_shape h1 hshape he
          have hq3nz := coeff_at_ne_zero h₃ (by decide)
          have ha : a ≠ 0 := by
            intro ha
            have ho4 : o.natDegree ≤ 8 := by rw [ho]; exact add_bound ((natDegree_C_mul_le _ _).trans h3) (he'.1.trans (by decide))
            have hg4d : g4.natDegree ≤ 8 := by rw [hg4]; exact add_bound ((natDegree_C_mul_le _ _).trans h3) (hm''.1.trans (by decide))
            have hf4d : f4.natDegree ≤ 4 := by simpa [hf4,ha] using hl'.1
            have hq4 : q4.natDegree ≤ 14 := natDegree_mul_le.trans (by omega)
            have hz : p.natDegree ≤ 14 := by rw [hp]; exact add_bound ((natDegree_C_mul_le _ _).trans hq4) (ho4.trans (by decide))
            omega
          have hb : b ≠ 0 := by
            intro hb
            have ho4 : o.natDegree ≤ 8 := by rw [ho]; exact add_bound ((natDegree_C_mul_le _ _).trans h3) (he'.1.trans (by decide))
            have hf4d : f4.natDegree ≤ 8 := by rw [hf4]; exact add_bound ((natDegree_C_mul_le _ _).trans h3) (hl'.1.trans (by decide))
            have hg4d : g4.natDegree ≤ 4 := by simpa [hg4,hb] using hm''.1
            have hq4 : q4.natDegree ≤ 14 := natDegree_mul_le.trans (by omega)
            have hz : p.natDegree ≤ 14 := by rw [hp]; exact add_bound ((natDegree_C_mul_le _ _).trans hq4) (ho4.trans (by decide))
            omega
          let s := q3.coeff 8
          let K : RP := C s⁻¹*q3
          let L : RP := C (a*s)⁻¹*l
          let M : RP := C (b*s)⁻¹*m
          have hs : s ≠ 0 := hq3nz
          have hA : a*s ≠ 0 := mul_ne_zero ha hs
          have hB : b*s ≠ 0 := mul_ne_zero hb hs
          have hKd : K.natDegree = 8 := by dsimp [K]; rw [natDegree_C_mul_of_isUnit (inv_ne_zero hs).isUnit,h₃]
          have hK8 : K.coeff 8 = 1 := by dsimp [K]; rw [coeff_C_mul]; exact inv_mul_cancel₀ hs
          have hK7 : K.coeff 7 = 2*w := by
            dsimp [K]
            rw [coeff_C_mul,hq37]
            change s⁻¹*(2*w*s) = _
            field_simp
          have hLs : Shape w L := shape_scale hl' _
          have hMs : Shape w M := shape_scale hm'' _
          have hfNorm : f4 = C (a*s)*(K+L) := by
            rw [hf4]
            dsimp [K,L]
            simp only [mul_add,← mul_assoc,← C_mul]
            congr 2 <;> field_simp
          have hgNorm : g4 = C (b*s)*(K+M) := by
            rw [hg4]
            dsimp [K,M]
            simp only [mul_add,← mul_assoc,← C_mul]
            congr 2 <;> field_simp
          have hmon (A : RP) (hh : Shape w A) : (K+A).Monic := by
            unfold Monic leadingCoeff
            rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hKd]; exact hh.1.trans_lt (by decide)),hKd,
              coeff_add,hK8,coeff_eq_zero_of_natDegree_lt (hh.1.trans_lt (by decide)),add_zero]
          have hnormProd : q4 = C ((a*s)*(b*s))*((K+L)*(K+M)) := by
            change f4*g4 = _
            rw [hfNorm,hgNorm]
            simp only [C_mul]
            ring
          have hprod8 (A : RP) (hh : Shape w A) : (K+A).natDegree = 8 := by
            rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hKd]; exact hh.1.trans_lt (by decide)),hKd]
          have hprod16 : ((K+L)*(K+M)).natDegree = 16 := by
            rw [natDegree_mul (hmon L hLs).ne_zero (hmon M hMs).ne_zero,hprod8 L hLs,hprod8 M hMs]
          have hcoeff16 : ((K+L)*(K+M)).coeff 16 = 1 := by
            rw [← hprod16, coeff_natDegree]
            exact ((hmon L hLs).mul (hmon M hMs)).leadingCoeff
          have ho4 : o.natDegree ≤ 8 := by rw [ho]; exact add_bound ((natDegree_C_mul_le _ _).trans h3) (he'.1.trans (by decide))
          have hc : c ≠ 0 := by
            intro hz
            have hpo : p = o := by simp [hp,hz]
            rw [hpo] at hhigh
            omega
          let z := (c*((a*s)*(b*s)))⁻¹
          have hz₀ : c*((a*s)*(b*s)) ≠ 0 := mul_ne_zero hc (mul_ne_zero hA hB)
          have hz : z ≠ 0 := inv_ne_zero hz₀
          have hmain : z*(c*((a*s)*(b*s))) = 1 := inv_mul_cancel₀ hz₀
          have hm : (C z*p).coeff 16 = 1 := by
            rw [coeff_C_mul,topCoeff hp (show o.natDegree < 16 by omega),hnormProd,coeff_C_mul,hcoeff16,mul_one,hmain]
          refine ⟨z,hz,hm,?_⟩
          have hbase : C z*p = (K+L)*(K+M)+C (z*(d*s))*K+C z*e := by
            have hq3' : q3 = C s*K := by dsimp [K]; rw [← mul_assoc,← C_mul,mul_inv_cancel₀ hs,C_1,one_mul]
            rw [hp,hnormProd,ho,hq3']
            have hh : C z * C c * C (a*s*(b*s)) = 1 := by rw [mul_assoc, ← C_mul, ← C_mul, hmain, C_1]
            have hscalar : C z*C d*C s = C (z*(d*s)) := by rw [mul_assoc, ← C_mul, ← C_mul]
            calc
              _ = (C z*C c*C (a*s*(b*s)))*((K+L)*(K+M))+(C z*C d*C s)*K+C z*e := by ring
              _ = _ := by rw [hh,hscalar,one_mul]
          let D := z*(d*s)
          let e0 := C z*e
          have he0 : Shape w e0 := shape_scale he' z
          let A0 := C ((1:ℝ)/2)*(L+M)
          let U := K + (A0 + C (D/2))
          let V := C ((1:ℝ)/2)*L + C (-(1:ℝ)/2)*M
          let Z := e0 + (C (-D)*A0+C (-(D/2)^2))
          have hA0 : Shape w A0 := shape_scale (shape_add hLs hMs) _
          have hUlow : Shape w (A0 + C (D/2)) := shape_add hA0 (shape_of_low (by simp))
          have hV := shape_add (shape_scale hLs ((1:ℝ)/2)) (shape_scale hMs (-(1:ℝ)/2))
          have hZ : Shape w Z := shape_add he0 (shape_add (shape_scale hA0 _) (shape_of_low (by simp)))
          have hU8 : U.coeff 8 = 1 := by
            dsimp [U]
            rw [coeff_add,hK8,coeff_eq_zero_of_natDegree_lt (hUlow.1.trans_lt (by decide)),add_zero]
          have hU7 : U.coeff 7 = 2*w := by
            dsimp [U]
            rw [coeff_add,hK7,coeff_eq_zero_of_natDegree_lt (hUlow.1.trans_lt (by decide)),add_zero]
          have hw : U.coeff 7/2 = w := by rw [hU7]; ring
          refine ⟨⟨U,V,Z,add_bound hKd.le (hUlow.1.trans (by decide)),hU8,hV.1,hZ.1,
            hw.symm ▸ hV.2,hw.symm ▸ hZ.2,?_⟩⟩
          rw [hbase]
          apply Polynomial.funext
          intro x
          dsimp [U,V,Z,A0,D,e0]
          simp only [eval_add,eval_mul,eval_C,eval_sub]
          ring

#print axioms normal_form_of_budget
end
end MatrixSign.Optimality
