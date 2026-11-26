import TwinMatrix
open Matrix Finset
open scoped BigOperators Matrix
namespace FinalistSeparation
open RobustD
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- A is none, B is some none, ordinary items are some (some i). -/
noncomputable def twinC (u v : ℝ) : Option (Option I) → Option (Option I) → ℝ
  | none, some (some _) | some (some _), none
  | some none, some (some _) | some (some _), some none => u
  | some (some _), some (some _) => v
  | _, _ => 0

lemma twinC_symm (u v : ℝ) (a b : Option (Option I)) :
    twinC u v a b = twinC u v b a := by
  rcases a with (_|(_|i)) <;> rcases b with (_|(_|j)) <;> rfl

lemma symmetric_info (c : Option (Option I) → Option (Option I) → ℝ)
    (hc : ∀ a b, c a b = c b a) (i j : Option I) :
    info (edgeAtom (I:=Option I)) (fun e => c e.1 e.2/2) i j =
      (if i=j then ∑ b, c (some i) b else 0)-c (some i) (some j) := by
  let d (i : Option I) (a : Option (Option I)) : ℝ := if a=some i then 1 else 0
  have pick (i : Option I) (f : Option (Option I) → ℝ) :
      (∑ a, d i a * f a) = f (some i) := by simp [d,ite_mul]
  have pick2 (i j : Option I) (f : Option (Option I) → ℝ) :
      (∑ a, d i a * d j a * f a) =
      if i=j then f (some i) else 0 := by
    simp_rw [mul_assoc]
    rw [pick]
    by_cases h:i=j <;> simp [d,h]
  have he (a b : Option (Option I)) :
      (c a b/2)*((d i a-d i b)*(d j a-d j b)) =
      (d i a*d j a*c a b - d i a*(d j b*c a b) -
        d j a*(d i b*c a b) + d i b*d j b*c a b)/2 := by ring
  unfold info
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [Fintype.sum_prod_type]
  change (∑ a, ∑ b, c a b/2*((d i a-d i b)*(d j a-d j b))) = _
  simp_rw [he, ← Finset.sum_div, Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp_rw [←Finset.mul_sum]
  rw [pick2,pick,pick,pick,pick]
  have hlast : (∑ a, ∑ b, d i b*d j b*c a b) =
      if i=j then ∑ b, c (some i) b else 0 := by
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum, fun (a b : Option (Option I)) => hc a b]
    simpa only [hc (some i)] using pick2 i j (fun a => ∑ b, c a b)
  rw [hlast, hc (some j) (some i)]
  ring

lemma twinC_row (u v : ℝ) (i : Option I) :
    (∑ b, twinC u v (some i) b) = match i with
      | none => dim I*u
      | some _ => 2*u+dim I*v := by
  cases i <;> simp [Fintype.sum_option,twinC,dim,nsmul_eq_mul] <;> ring

theorem twin_info (u v : ℝ) :
    info (edgeAtom (I:=Option I)) (fun e => twinC u v e.1 e.2/2) =
      twinM u v := by
  ext i j
  rw [symmetric_info _ (twinC_symm u v),twinC_row]
  obtain (_|i) := i <;> obtain (_|j) := j <;> simp [twinM,twinC]

end FinalistSeparation
