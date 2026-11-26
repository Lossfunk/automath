import TwinTrace
import DirectVote

open Matrix Finset
open scoped BigOperators Matrix
namespace FinalistSeparation
open RobustD
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

noncomputable def den (k : ℝ) := (k+1)*(5*k+4)
noncomputable def U (k : ℝ) := 2/den k
noncomputable def V (k : ℝ) := (5*k-4)/(2*k*den k)
noncomputable def C (k : ℝ) := 9*U k/4
noncomputable def R (k : ℝ) := 2*V k

/-- Ordered representation; swapping endpoints changes the observation, not its Fisher atom. -/
noncomputable def qStar (k : ℝ) (a b : Option (Option I)) : ℝ :=
  if a=b then 0 else twinC (C k) (R k) a b

noncomputable def strength (world : Bool) : Option (Option I) → ℝ
  | none => if world then 2 else 1/2
  | some none => if world then 1/2 else 2
  | some (some _) => 1
noncomputable def trial (world : Bool) (e : Edge (Option I)) : ℝ :=
  strength world e.1 / (strength world e.1 + strength world e.2)
noncomputable def fisher (world : Bool) (e : Edge (Option I)) : ℝ :=
  trial world e * (1-trial world e)

lemma den_pos {k : ℝ} (hk : 0<k) : 0<den k := by unfold den; positivity
lemma U_pos {k : ℝ} (hk : 0<k) : 0<U k := div_pos (by norm_num) (den_pos hk)
lemma V_nonneg {k : ℝ} (hk : 4≤k) : 0≤V k := by
  have hp : 0<k := by linarith
  exact div_nonneg (by linarith) (by unfold den; positivity)

lemma scale_twin (k : ℝ) (hk : 4≤k) :
    2*U k+k*V k=1/(2*(k+1)) := by
  have h : 0<k := by linarith
  unfold U V den
  field_simp [h.ne', (show k+1 ≠ 0 by linarith), (show 5*k+4≠0 by linarith)] <;> ring

lemma trial_valid (w : Bool) (e : Edge (Option I)) : 0≤trial w e ∧ trial w e≤1 := by
  rcases e with ⟨(_|(_|i)),(_|(_|j))⟩ <;> cases w <;> norm_num [trial,strength]

lemma twin_fisher_info (w : Bool) :
    info (edgeAtom (I:=Option I)) (fun e => qStar (dim I) e.1 e.2*fisher w e) =
      twinM (U (dim I)) (V (dim I)) := by
  rw [←twin_info]
  unfold info
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ -
  by_cases h:a=b
  · subst b; rw [edgeAtom_same]; simp
  · congr 1
    rcases a with (_|(_|i)) <;> rcases b with (_|(_|j)) <;> cases w <;>
      norm_num [qStar,h,twinC,fisher,trial,strength,C,R] <;> ring

lemma qStar_nonneg (k : ℝ) (hk : 4≤k) (a b : Option (Option I)) : 0≤qStar k a b := by
  have hU := U_pos (show 0<k by linarith)
  have hV := V_nonneg hk
  by_cases h:a=b
  · simp [qStar,h]
  · rcases a with (_|(_|i)) <;> rcases b with (_|(_|j)) <;>
      simp [qStar,h,twinC,C,R,hU.le,hV] <;> positivity

lemma qStarOrd_sum (k : ℝ) (i : I) :
    (∑ j : I, qStar k (some (some i)) (some (some j))) = (dim I-1)*R k := by
  have hh (j : I) : qStar k (some (some i) : Option (Option I)) (some (some j))
      = R k-(if i=j then R k else 0) := by by_cases h:i=j <;> simp [qStar,twinC,h]
  simp_rw [hh,Finset.sum_sub_distrib]
  simp [dim,nsmul_eq_mul,eq_comm,sub_mul]

lemma qStar_sum (hk : 4≤dim I) :
    (∑ e : Edge (Option I), qStar (dim I) e.1 e.2) = 1 := by
  let k := dim I
  have h0 (i : I) : ∑ b : Option (Option I), qStar k (some (some i)) b =
      2*C k+(k-1)*R k := by
    rw [Fintype.sum_option,Fintype.sum_option,qStarOrd_sum]
    simp [qStar,twinC,k]; ring
  have h1 : ∑ b : Option (Option I), qStar k (none : Option (Option I)) b = k*C k := by
    simp [Fintype.sum_option,qStar,twinC,k,dim,nsmul_eq_mul]
  have h2 : ∑ b : Option (Option I), qStar k (some none : Option (Option I)) b = k*C k := by
    simp [Fintype.sum_option,qStar,twinC,k,dim,nsmul_eq_mul]
  rw [Fintype.sum_prod_type]
  change (∑ a : Option (Option I), ∑ b : Option (Option I), qStar k a b) = 1
  rw [Fintype.sum_option,h1,Fintype.sum_option,h2]
  simp_rw [h0,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change k*C k+(k*C k+k*(2*C k+(k-1)*R k))=1
  have hk' : 0<k := dim_pos
  unfold C R U V den
  field_simp [hk'.ne', (show k+1 ≠ 0 by linarith), (show 5*k+4≠0 by linarith)] <;> ring

end FinalistSeparation
