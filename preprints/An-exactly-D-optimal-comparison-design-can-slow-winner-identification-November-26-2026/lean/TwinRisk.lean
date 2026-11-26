import TwinOptimal
open Matrix Finset
open scoped BigOperators Matrix
namespace FinalistSeparation
open RobustD
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

def crossEdge (e : Edge (Option I)) : Bool :=
  match e.1,e.2 with
  | none,some (some _) | some (some _),none
  | some none,some (some _) | some (some _),some none => true
  | _,_ => false

def crossSet (I : Type*) [Fintype I] [DecidableEq I] : Finset (Edge (Option I)) :=
  Finset.univ.filter fun e => crossEdge e = true

lemma crossStar_mass :
    (∑ e ∈ crossSet I, qStar (dim I) e.1 e.2) = 4*dim I*C (dim I) := by
  unfold crossSet
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  let k := dim I
  let F (a b : Option (Option I)) :=
    if crossEdge (a,b) = true then qStar k a b else 0
  change (∑ a, ∑ b, F a b) = 4*k*C k
  have hf1 : ∑ b : Option (Option I), F none b = k*C k := by
    simp [F,Fintype.sum_option,crossEdge,qStar,twinC,k,dim,nsmul_eq_mul]
  have hf2 : ∑ b : Option (Option I), F (some none) b = k*C k := by
    simp [F,Fintype.sum_option,crossEdge,qStar,twinC,k,dim,nsmul_eq_mul]
  have hf3 (i : I) : ∑ b : Option (Option I), F (some (some i)) b = 2*C k := by
    simp [F,Fintype.sum_option,crossEdge,qStar,twinC,two_mul]
  rw [Fintype.sum_option,hf1,Fintype.sum_option,hf2]
  simp_rw [hf3,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change k*C k+(k*C k+k*(2*C k))=_
  ring

lemma crossStar_closed :
    (∑ e ∈ crossSet I, qStar (dim I) e.1 e.2) = 18*dim I/den (dim I) := by
  rw [crossStar_mass,C,U]
  ring

lemma direct_trials :
    trial true ((none,some none):Edge (Option I)) = 4/5 ∧
    trial false ((none,some none):Edge (Option I)) = 1/5 := by
  norm_num [trial,strength]

theorem direct_risk (N : ℕ) :
    ∃ g : (Fin N→Bool)→ℝ, (∀ t, 0≤g t ∧ g t≤1) ∧
      priorError (bernMass (trial true ((none,some none):Edge (Option I))))
        (bernMass (trial false ((none,some none):Edge (Option I)))) g ≤
        (4/5)^N/2 := by
  obtain ⟨g,hg,he⟩ := direct_comparison_upper (4/5) (by norm_num) (by norm_num) N
  rw [(direct_trials (I:=I)).1,(direct_trials (I:=I)).2]
  have hh : Real.sqrt ((4/5)*(1-(4/5)))=2/5 := by
    rw [show (4/5:ℝ)*(1-4/5)=(2/5)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [hh,show (2:ℝ)*(2/5)=4/5 by norm_num,show (1:ℝ)-4/5=1/5 by norm_num] at he
  exact ⟨g,hg,he⟩

lemma trial_agree_outside (e : Edge (Option I)) (h : e∉crossSet I) (hd : directEdge e = false) :
    trial true e = trial false e := by
  rcases e with ⟨(_|(_|i)),(_|(_|j))⟩ <;>
    simp_all [crossSet,crossEdge,directEdge] <;> norm_num [trial,strength]

lemma directStar_zero {k : ℝ} {e : Edge (Option I)} (h : directEdge e = true) :
    qStar k e.1 e.2=0 := by
  rcases e with ⟨(_|(_|i)),(_|(_|j))⟩ <;> simp_all [directEdge,qStar,twinC]

theorem twin_iid_risk (q : Edge (Option I)→ℝ) (N : ℕ)
    (g : (Fin N→Edge (Option I)×Bool)→ℝ) (hq : ∀ e, 0≤q e) (hs : ∑ e,q e=1)
    (hd : ∀ e, directEdge e = true → q e=0) (hg : ∀ t, 0≤g t ∧ g t≤1) :
    (1-∑ e ∈ crossSet I,q e)^N/2 ≤ priorError (experiment q (trial true))
      (experiment q (trial false)) g := by
  let a := experiment q (trial true)
  let b := experiment q (trial false)
  let S := (crossSet I)ᶜ ×ˢ (Finset.univ : Finset Bool)
  have H := iid_common_event_lower a b S N g
    (fun x => mul_nonneg (hq x.1) (bernMass_pos (trial_valid true _) _))
    (fun x => mul_nonneg (hq x.1) (bernMass_pos (trial_valid false _) _)) hg (by
      intro x hx
      have hh := Finset.mem_compl.mp (Finset.mem_product.mp hx).1
      cases he:directEdge x.1 with
      | true => simp [a,b,experiment,hd x.1 he]
      | false => simp [a,b,experiment,trial_agree_outside x.1 hh he])
  have hsum e : (∑ y : Bool, a (e,y))=q e := by
    simp only [a,experiment]
    rw [←Finset.mul_sum,bernMass_sum,mul_one]
  have he : ∑ x∈S,a x = 1-∑ e∈crossSet I,q e := by
    unfold S
    rw [Finset.sum_product]
    simp_rw [hsum]
    have hh := Finset.sum_compl_add_sum (crossSet I) q
    rw [hs] at hh
    linarith
  rwa [he] at H

end FinalistSeparation
