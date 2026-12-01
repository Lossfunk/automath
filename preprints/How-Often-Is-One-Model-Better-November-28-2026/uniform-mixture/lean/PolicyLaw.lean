import PolicyOracle
import PolicyCap
import Mathlib.Data.Fintype.Sigma

noncomputable section
open scoped BigOperators
namespace UniformPolicy
attribute [local instance] Classical.propDecidable

structure QueryLaw (T O : Type) [Fintype O] where
  mass : T→O→ℝ
  nonneg : ∀ t o,0 ≤ mass t o
  total : ∀ t,(∑ o,mass t o)=1

namespace Query
variable {T O Y Z : Type} [Fintype O]

def Leaf : Query T O Y → Type
  | .pure _ => Unit
  | .ask _ g => Σ o, Leaf (g o)

instance leafFinite (p : Query T O Y) : Fintype p.Leaf := by
  induction p with
  | pure y => exact (inferInstance : Fintype Unit)
  | ask i g ih =>
    letI : ∀ o,Fintype (g o).Leaf := ih
    exact (inferInstance : Fintype (Σ o, Leaf (g o)))

def leafMass (L : QueryLaw T O) : (p : Query T O Y) → p.Leaf → ℝ
  | .pure _, _ => 1
  | .ask i g, w => L.mass i w.1 * leafMass L (g w.1) w.2

def leafValue : (p : Query T O Y) → p.Leaf → Y
  | .pure y, _ => y
  | .ask _ g, w => leafValue (g w.1) w.2

def leafDepth : (p : Query T O Y) → p.Leaf → ℕ
  | .pure _, _ => 0
  | .ask _ g, w => leafDepth (g w.1) w.2+1

def expect (L : QueryLaw T O) : Query T O Y → (Y→ℝ) → ℝ
  | .pure y, f => f y
  | .ask i k,f => ∑ o,L.mass i o * expect L (k o) f

def expectDepth (L : QueryLaw T O) : Query T O Y → (ℕ→Y→ℝ) → ℝ
  | .pure y, f => f 0 y
  | .ask i k, f => ∑ o,L.mass i o * expectDepth L (k o) (fun d y => f (d+1) y)

theorem leafMass_nonneg (L : QueryLaw T O) (p : Query T O Y) (w : p.Leaf) :
    0 ≤ p.leafMass L w := by
  induction p with
  | pure y => norm_num [leafMass]
  | ask i g ih => exact mul_nonneg (L.nonneg i w.1) (ih _ _)

theorem leafMass_total (L : QueryLaw T O) (p : Query T O Y) :
    (∑ w,p.leafMass L w)=1 := by
  induction p with
  | pure y => change (∑ _ : Unit,(1:ℝ))=1; simp
  | ask i g ih =>
    change (∑ w : Σ o,(g o).Leaf, L.mass i w.1 * (g w.1).leafMass L w.2)=1
    simp only [Fintype.sum_sigma,← Finset.mul_sum,ih,mul_one,L.total]

theorem expectDepth_leaves (L : QueryLaw T O) (p : Query T O Y) (f : ℕ→Y→ℝ) :
    p.expectDepth L f = ∑ w,p.leafMass L w * f (p.leafDepth w) (p.leafValue w) := by
  induction p generalizing f with
  | pure y => change f 0 y=∑ _ : Unit,1*f 0 y; simp
  | ask i g ih =>
    change (∑ o,L.mass i o*(g o).expectDepth L (fun d y => f (d+1) y)) =
      ∑ w : Σ o,(g o).Leaf, (L.mass i w.1 * (g w.1).leafMass L w.2) *
        f ((g w.1).leafDepth w.2+1) ((g w.1).leafValue w.2)
    simp only [Fintype.sum_sigma,ih,Finset.mul_sum,mul_assoc]

theorem expectDepth_ignore (L : QueryLaw T O) (p : Query T O Y) (f : Y→ℝ) :
    p.expectDepth L (fun _ y => f y)=p.expect L f := by
  induction p with
  | pure _ => rfl
  | ask _ _ ih => simp only [expectDepth,expect,ih]

theorem expect_bind (L : QueryLaw T O) (p : Query T O Y) (k : Y→Query T O Z) (f : Z→ℝ) :
    (p.bind k).expect L f = p.expect L (fun y => (k y).expect L f) := by
  induction p with
  | pure _ => rfl
  | ask _ _ ih => simp only [bind,expect,ih]

theorem expectDepth_bind (L : QueryLaw T O) (p : Query T O Y) (k : Y→Query T O Z) (f : ℕ→Z→ℝ) :
    (p.bind k).expectDepth L f =
      p.expectDepth L (fun d y => (k y).expectDepth L (fun e z => f (d+e) z)) := by
  induction p generalizing f with
  | pure _ => simp [bind,expectDepth]
  | ask t g ih =>
    simp only [bind,expectDepth,ih]
    apply Finset.sum_congr rfl
    intro o _
    simp_rw [show ∀ d e : ℕ, d+e+1=d+1+e from fun d e => by omega]

theorem expectDepth_cut (L : QueryLaw T O) (p : Query T O Y) (b : ℕ) (f : Option Y→ℝ) :
    (p.cut b).expect L f =
      p.expectDepth L (fun d y => if d≤b then f (some y) else f none) := by
  induction p generalizing b with
  | pure _ => simp [cut,expect,expectDepth]
  | ask t g ih =>
    cases b with
    | zero =>
      have hc (p : Query T O Y) : p.expectDepth L (fun _ _ => f none)=f none := by
        rw [expectDepth_leaves]
        simp only [← Finset.sum_mul,leafMass_total,one_mul]
      simp only [cut,expect,expectDepth,Nat.not_succ_le_zero,(show ∀ d : ℕ, ¬ d+1≤0 from fun d => by omega),if_false,hc,← Finset.sum_mul,L.total,one_mul]
    | succ b => simp only [cut,expect,expectDepth,ih,Nat.succ_le_succ_iff]

end Query

theorem homogeneous_query_tail {T O Y : Type} [Fintype O] {n M : ℕ} (L : QueryLaw T O)
    (p : Query T O Y) (eval : Y→Grid M) (B : ℕ) (s : ℝ) (hB : 0<B) (hs : 0<s) (hn : 0<n) :
    let out : Fin n→p.Leaf→Grid M := fun _ w => eval (p.leafValue w)
    let cost : Fin n→p.Leaf→ℕ := fun _ w => p.leafDepth w
    let pm : Fin n→p.Leaf→ℝ := fun _ w => p.leafMass L w
    (∑ w, productMass pm w * (if ¬ (cappedGrid out cost B w).elim False
      (fun x => ∀ j,|x j-blockCenter pm out j|≤s) then 1 else 0)) ≤
      (16*(n:ℝ)*(p.expect L (fun y => (totalVariation (gridIncrements (eval y)))^2))) /
        ((n:ℝ)*s)^2 + (n:ℝ)*(p.expectDepth L (fun d _ => (d:ℝ)))/(B:ℝ) := by
  classical
  dsimp only
  refine (cap_grid_tail _ (fun _ => p.leafMass_nonneg L) (fun _ => p.leafMass_total L) _ _ B s hB hs hn).trans (le_of_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,costBound]
  rw [← p.expectDepth_ignore L, p.expectDepth_leaves L (fun _ y => (totalVariation (gridIncrements (eval y)))^2), p.expectDepth_leaves L (fun d _ => (d:ℝ))]
  ring

end UniformPolicy
#print axioms UniformPolicy.Query.expectDepth_cut
#print axioms UniformPolicy.homogeneous_query_tail
