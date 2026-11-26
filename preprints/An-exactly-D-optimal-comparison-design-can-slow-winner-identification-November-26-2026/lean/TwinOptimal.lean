import TwinChoice
open Matrix Finset
open scoped BigOperators Matrix
namespace FinalistSeparation
open RobustD
set_option maxHeartbeats 2200000
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

def directEdge (e : Edge (Option I)) : Bool :=
  match e.1,e.2 with
  | none,some none | some none,none => true
  | _,_ => false

noncomputable def FInfo (w : Bool) (q : Edge (Option I) → ℝ) :=
  info (edgeAtom (I:=Option I)) (fun e => q e*fisher w e)

lemma twin_sensitivity (hk : 4≤dim I) (w : Bool) (e : Edge (Option I)) :
    fisher w e * (((FInfo (I:=I) w (fun e => qStar (dim I) e.1 e.2))⁻¹)*edgeAtom e).trace =
      if e.1=e.2 then 0 else if directEdge e then
        (dim I+1) - (dim I+1)*(5*dim I-16)/(25*dim I)
      else dim I+1 := by
  let k := dim I
  have hp : 0<k := dim_pos
  have hu := U_pos hp
  have hz : 2*U k+dim I*V k = 1/(2*(k+1)) := scale_twin k hk
  have hzz : 2*U k+dim I*V k ≠ 0 := by rw [hz]; positivity
  rw [FInfo,twin_fisher_info,twin_inverse _ _ hu.ne' hzz]
  rcases e with ⟨a,b⟩
  rw [trace_atom_general]
  by_cases hab:a=b
  · subst b; simp
  · rcases a with (_|(_|i)) <;> rcases b with (_|(_|j)) <;> cases w
    all_goals try (exact False.elim (hab rfl))
    all_goals simp only [lift,twinInv,Matrix.of_apply,Prod.fst,Prod.snd]
    all_goals try rw [hz]
    all_goals try simp only [Option.some.injEq] at hab
    all_goals norm_num [hab, directEdge, fisher,trial,strength,U,den,Ne.symm hab]
    all_goals
      (try field_simp [hp.ne', (show k+1 ≠ 0 by linarith), (show 5*k+4 ≠ 0 by linarith)]) <;> ring

theorem twin_max (hk : 4≤dim I) (w : Bool) (q : Edge (Option I) → ℝ)
    (hq : ∀ e, 0≤q e) (hs : ∑ e,q e=1) (hpd : (FInfo w q).PosDef) :
    Real.log (FInfo w q).det ≤ Real.log (FInfo (I:=I) w (fun e => qStar (dim I) e.1 e.2)).det ∧
    (Real.log (FInfo w q).det = Real.log (FInfo (I:=I) w (fun e => qStar (dim I) e.1 e.2)).det →
      ∀ e, directEdge e = true → q e=0) := by
  let k := dim I
  let p (e : Edge (Option I)) := qStar k e.1 e.2
  have hp : 0 < k := dim_pos
  have gap : 0 < (k+1)*(5*k-16)/(25*k) := by
    apply div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  have hM : (FInfo w p).PosDef := by
    rw [FInfo,twin_fisher_info]
    exact twin_posdef _ _ (U_pos hp) (V_nonneg hk)
  obtain ⟨a, ha, _, _, _, ht⟩ := logdet_tangent_sandwich (edgeAtom (I:=Option I))
    (fun e => p e*fisher w e) (fun e => groundEdge_psd e.1 e.2)
    (fun e => mul_nonneg (qStar_nonneg k hk _ _)
      (mul_nonneg (trial_valid w e).1 (sub_nonneg.mpr (trial_valid w e).2))) hM
  have hb (e : Edge (Option I)) : a e*(q e*fisher w e) ≤ q e*(k+1) := by
    rw [ha]
    calc
      _ = q e * (fisher w e * (((FInfo w p)⁻¹)*edgeAtom e).trace) := by unfold FInfo; ring
      _ ≤ _ := by
        rw [twin_sensitivity hk]
        apply mul_le_mul_of_nonneg_left _ (hq e)
        split
        · linarith
        · split <;> linarith
  have hc (e : Edge (Option I)) (he : directEdge e = true) (hpos : 0<q e) :
      a e*(q e*fisher w e) < q e*(k+1) := by
    have hne : e.1≠e.2 := by
      rcases e with ⟨(_|(_|i)),(_|(_|j))⟩ <;> simp_all [directEdge]
    rw [ha]
    calc
      _ = q e * (fisher w e * (((FInfo w p)⁻¹)*edgeAtom e).trace) := by unfold FInfo; ring
      _ < _ := by
        rw [twin_sensitivity hk,if_neg hne,if_pos he]
        exact mul_lt_mul_of_pos_left (sub_lt_self _ gap) hpos
  have hr := ht (fun e => q e*fisher w e) hpd
  have hs' : (∑ e,q e*(k+1)) = k+1 := by rw [←Finset.sum_mul,hs,one_mul]
  have hd : (Fintype.card (Option I):ℝ)=k+1 := size_relation
  rw [hd] at hr
  change Real.log (FInfo w q).det - Real.log (FInfo w p).det ≤ _ at hr
  refine ⟨?_,?_⟩
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun e _ => hb e)
    rw [hs'] at h
    linarith
  · intro eq e he
    by_contra hqne
    have hpos : 0<q e := lt_of_le_of_ne (hq e) (Ne.symm hqne)
    have h := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => hb i) ⟨e, Finset.mem_univ _, hc e he hpos⟩
    rw [hs'] at h
    linarith

#print axioms twin_max
end FinalistSeparation
