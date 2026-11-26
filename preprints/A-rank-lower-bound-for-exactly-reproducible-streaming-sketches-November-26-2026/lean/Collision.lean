import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace CanonicalSketch

variable {K S : Type*} [Fintype K]

abbrev Hist (K : Type*) := K → ℕ

def mass (x : Hist K) : ℕ := ∑ i, x i

def Congruent (sketch : Hist K → S) :=
  ∀ x y, sketch x=sketch y → ∀ z, sketch (x+z)=sketch (y+z)

def delta (x y : Hist K) : K → ℤ := fun i => (x i : ℤ)-(y i : ℤ)

def collisions (sketch : Hist K → S) (hs : Congruent sketch) : AddSubgroup (K → ℤ) where
  carrier := {v | ∃ x y, mass x=mass y ∧ sketch x=sketch y ∧ delta x y=v}
  zero_mem' := ⟨0,0,rfl,rfl,by funext i; simp [delta]⟩
  add_mem' := by
    rintro _ _ ⟨x,y,hm,hxy,rfl⟩ ⟨z,w,hn,hzw,rfl⟩
    refine ⟨x+z,y+w,?_,?_,?_⟩
    · simp only [mass,Pi.add_apply,Finset.sum_add_distrib] at *
      rw [hm,hn]
    · exact (hs x y hxy z).trans (by simpa only [add_comm y] using hs z w hzw y)
    · funext i
      simp only [delta,Pi.add_apply,Int.natCast_add]
      ring
  neg_mem' := by
    rintro _ ⟨x,y,hm,hxy,rfl⟩
    refine ⟨y,x,hm.symm,hxy.symm,?_⟩
    funext i
    simp [delta,neg_sub]

lemma amplify {sketch : Hist K → S} (hs : Congruent sketch)
    (c a b : Hist K) (he : sketch (c+a)=sketch (c+b)) (n : ℕ) :
    sketch (c+n•a)=sketch (c+n•b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := hs _ _ ih a
    have h2 := hs _ _ he (n•b)
    rw [succ_nsmul,succ_nsmul]
    calc
      sketch (c+(n•a+a)) = sketch ((c+n•a)+a) := by rw [add_assoc]
      _ = sketch ((c+n•b)+a) := h1
      _ = sketch ((c+a)+n•b) := by rw [add_right_comm]
      _ = sketch ((c+b)+n•b) := h2
      _ = sketch (c+(n•b+b)) := by rw [add_right_comm,add_assoc]

noncomputable def evalHist (q : K → ℝ) (x : Hist K) : ℝ := ∑ i, q i*(x i:ℝ)
noncomputable def evalInt (q : K → ℝ) (v : K → ℤ) : ℝ := ∑ i, q i*(v i:ℝ)
noncomputable def intL1 (v : K → ℤ) : ℝ := ∑ i, |(v i:ℝ)|

lemma eval_affine (q : K→ℝ) (c a : Hist K) (n : ℕ) :
    evalHist q (c+n•a) = evalHist q c+(n:ℝ)*evalHist q a := by
  simp only [evalHist,Pi.add_apply,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,Nat.cast_id,Nat.cast_add,Nat.cast_mul,mul_add]
  rw [Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma mass_affine (c a : Hist K) (n : ℕ) : mass (c+n•a)=mass c+n*mass a := by
  simp only [mass,Pi.add_apply,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,Nat.cast_id]
  rw [Finset.sum_add_distrib,Finset.mul_sum]

lemma amplify_error {sketch : Hist K → S} (hs : Congruent sketch)
    (q : K→ℝ) (decode : S→ℝ) (eps : ℝ)
    (acc : ∀ x, |evalHist q x - decode (sketch x)| ≤ eps*mass x)
    {v : K→ℤ} (hv : v ∈ collisions sketch hs) :
    |evalInt q v| ≤ eps*intL1 v := by
  obtain ⟨x,y,_,hxy,rfl⟩ := hv
  let c : Hist K := fun i => min (x i) (y i)
  let a : Hist K := fun i => x i-c i
  let b : Hist K := fun i => y i-c i
  have hx : c+a=x := by funext i; exact Nat.add_sub_of_le (min_le_left _ _)
  have hy : c+b=y := by funext i; exact Nat.add_sub_of_le (min_le_right _ _)
  have he : sketch (c+a)=sketch (c+b) := by rw [hx,hy,hxy]
  have el : evalInt q (delta x y)=evalHist q a-evalHist q b := by
    conv_lhs => rw [←hx,←hy]
    simp only [evalInt,evalHist,delta,Pi.add_apply,Int.natCast_add,Int.cast_sub,Int.cast_add,Int.cast_natCast]
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hL : intL1 (delta x y) = (mass a:ℝ)+mass b := by
    unfold intL1 mass
    push_cast
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [delta,Int.cast_sub,Int.cast_natCast]
    by_cases hh : x i≤y i
    · simp [a,b,c,min_eq_left hh,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hh : (x i:ℝ)≤y i)),
        Nat.cast_sub hh]
    · have hh' : y i≤x i := le_of_lt (lt_of_not_ge hh)
      simp [a,b,c,min_eq_right hh',abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hh' : (y i:ℝ)≤x i)),
        Nat.cast_sub hh']
  by_contra! h
  have hp : 0 < |evalInt q (delta x y)|-eps*intL1 (delta x y) := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt (2*eps*(mass c:ℝ) / (|evalInt q (delta x y)|-eps*intL1 (delta x y)))
  have hh := (div_lt_iff₀ hp).mp hn
  have en := amplify hs c a b he n
  have qa := acc (c+n•a)
  have qb := acc (c+n•b)
  rw [←en] at qb
  have tri := abs_sub_le (evalHist q (c+n•a)) (decode (sketch (c+n•a))) (evalHist q (c+n•b))
  rw [abs_sub_comm (decode _) (evalHist q (c+n•b))] at tri
  have hu := tri.trans (add_le_add qa qb)
  rw [eval_affine,eval_affine,mass_affine,mass_affine] at hu
  push_cast at hu
  rw [show evalHist q c + (n:ℝ)*evalHist q a - (evalHist q c + (n:ℝ)*evalHist q b) =
      (n:ℝ)*(evalHist q a-evalHist q b) by ring,
    abs_mul,abs_of_nonneg (Nat.cast_nonneg _),←el] at hu
  rw [hL] at hh
  nlinarith only [hu,hh]

#print axioms amplify_error
end CanonicalSketch
