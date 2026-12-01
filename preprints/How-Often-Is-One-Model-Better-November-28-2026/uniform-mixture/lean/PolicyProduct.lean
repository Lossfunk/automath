import PolicySymmetry
import PolicyCenter
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
open scoped BigOperators
namespace UniformPolicy
variable {I A : Type*} [Fintype A]

def packed {n : ℕ} (id : Fin n → I) (w : Fin n → A×A) :
    List ((I×A×A)×ℝ) := List.ofFn fun i => ((id i,(w i).1,(w i).2),1)

def pairMass {n : ℕ} (id : Fin n→I) (p : I→A→ℝ) (w : Fin n → A×A) : ℝ :=
  productMass (fun i x => p (id i) x.1*p (id i) x.2) w

theorem joint_product {n : ℕ} (id : Fin n→I) (p : I→A→ℝ)
    (φ : List ((I×A×A)×ℝ) → ℝ) :
    jointDraw (List.ofFn id) p φ = ∑ w,pairMass id p w*φ (packed id w) := by
  induction n generalizing φ with
  | zero =>
    simp [jointDraw,pairMass,productMass,packed,List.ofFn_zero]
  | succ n ih =>
    rw [List.ofFn_succ]
    simp only [jointDraw]
    let e : (A×A) × (Fin n → A×A) ≃ (Fin (n+1) → A×A) := Fin.consEquiv (fun _ : Fin (n+1) => A×A)
    rw [← Fintype.sum_equiv e
      (fun w => pairMass id p (e w)*φ (packed id (e w)))
      (fun w => pairMass id p w*φ (packed id w)) (fun _ => rfl)]
    rw [Fintype.sum_prod_type (f:=fun w : (A×A) × (Fin n → A×A) =>
      pairMass id p (e w)*φ (packed id (e w))),Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    rw [ih (fun i => id i.succ) (fun zs => φ (((id 0,u,v),1)::zs))]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    have hhead : e ((u,v),w) 0 = (u,v) := by simp [e,Fin.consEquiv]
    have htail (j : Fin n) : e ((u,v),w) j.succ = w j := by simp [e,Fin.consEquiv]
    simp only [pairMass,productMass,Fin.prod_univ_succ, hhead, htail,packed,List.ofFn_succ,mul_assoc]

abbrev RowCurve (n M : ℕ) := Fin n → Fin (M+1) → ℝ

def incrementsCurve {n M : ℕ} (Y : RowCurve n M) (t : ℕ) : ℝ :=
  ∑ i,∑ j,if j.val≤t then Y i j else 0

theorem list_sum_ofFn {B : Type*} [AddCommMonoid B] {n : ℕ} (f : Fin n → B) :
    (List.ofFn f).sum = ∑ i,f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ,List.sum_cons,Fin.sum_univ_succ,ih]

omit [Fintype A] in
theorem packed_ghost_peak {n M : ℕ} (Y : Fin n → A → Fin (M+1) → ℝ)
    (w : Fin n→A×A) :
    variationPeak (diffIncrements Y) (packed (fun i => i) w) =
      maxSquared M (fun t => incrementsCurve (fun i => Y i (w i).1) t -
        incrementsCurve (fun i => Y i (w i).2) t) := by
  unfold variationPeak maxSquared
  congr 1
  funext t
  congr 1
  simp only [curveValue,packed,List.map_ofFn,list_sum_ofFn, Function.comp_def,one_mul,
    diffIncrements,incrementsCurve, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

end UniformPolicy
#print axioms UniformPolicy.joint_product
#print axioms UniformPolicy.packed_ghost_peak

