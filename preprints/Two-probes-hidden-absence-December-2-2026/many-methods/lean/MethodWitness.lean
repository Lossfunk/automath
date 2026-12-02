import MethodSymmetry

namespace HiddenAtom.Many
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def middle (K e : ℝ) := (K+e)/2
def midWeight (K e : ℝ) := 4*e*K/(K+e)^2
def limitWidth (K e : ℝ) := ((K-e)/(K+e))^2

def p (K e θ : ℝ) : Fin 5 → ℝ :=
  ![limitWidth K e,0,midWeight K e*(1-θ),midWeight K e*θ,0]
def q (K e : ℝ) : Fin 5 → ℝ := ![0,K/(K+e),0,0,e/(K+e)]
def inputs (e : ℝ) (u : I) (lo hi : I→ℝ) : Fin 5 → I → ℝ :=
  ![(fun _ => 0),(fun i => if i=u then e else 0),lo,hi,(fun _ => 1)]

theorem p_table (K e θ : ℝ) (f : Fin 5→ℝ) :
    expectation (p K e θ) f =
      limitWidth K e*f 0 + midWeight K e*((1-θ)*f 2+θ*f 3) := by
  simp [expectation,p,Fin.sum_univ_succ]
  ring

theorem q_table (K e : ℝ) (f : Fin 5→ℝ) :
    expectation (q K e) f = K/(K+e)*f 1+e/(K+e)*f 4 := by
  simp [expectation,q,Fin.sum_univ_succ]

theorem p_prob (K e θ : ℝ) (hK : 0<K) (he : 0<e) (ht : θ∈Set.Icc 0 1) :
    prob (p K e θ) := by
  have hm : 0≤midWeight K e := by unfold midWeight; positivity
  constructor
  · intro j
    fin_cases j
    · exact sq_nonneg _
    · exact le_rfl
    · exact mul_nonneg hm (sub_nonneg.mpr ht.2)
    · exact mul_nonneg hm ht.1
    · exact le_rfl
  · have h := p_table K e θ (fun _ => 1)
    simp only [expectation,mul_one] at h
    rw [h]
    unfold limitWidth midWeight
    field_simp [(add_pos hK he).ne']
    <;> ring

theorem q_prob (K e : ℝ) (hK : 0<K) (he : 0<e) : prob (q K e) := by
  have hk : 0<K+e := add_pos hK he
  constructor
  · intro j
    fin_cases j
    · exact le_rfl
    · exact div_nonneg hK.le hk.le
    · exact le_rfl
    · exact le_rfl
    · exact div_nonneg he.le hk.le
  · have h := q_table K e (fun _ => 1)
    simp only [expectation,mul_one] at h
    rw [h]
    field_simp [hk.ne']

theorem loHi_domain (e : ℝ) (u : I) (lo hi : I→ℝ) (he : 0<e) (he1 : e≤1)
    (dl : domain e lo) (dh : domain e hi) :
    ∀ j, domain e (inputs e u lo hi j) := by
  intro j
  fin_cases j
  · exact ⟨fun _ => ⟨le_rfl,zero_le_one⟩,Or.inl (fun _ => rfl)⟩
  · change domain e (fun i => if i=u then e else 0)
    exact ⟨fun i => by by_cases h : i=u <;> simp [h,he.le,he1],Or.inr ⟨u,by simp⟩⟩
  · exact dl
  · exact dh
  · exact ⟨fun _ => ⟨zero_le_one,le_rfl⟩,Or.inr ⟨u,he1⟩⟩

theorem subtables (e : ℝ) (u : I) (lo hi : I→ℝ) :
    subtotal (inputs e u lo hi 0) = 0 ∧
      subtotal (inputs e u lo hi 1) = e ∧
      subtotal (inputs e u lo hi 4) = count (I:=I) := by
  constructor
  · change (∑ i : I, (0:ℝ)) = _
    simp
  constructor
  · change (∑ i : I, if i=u then e else 0) = e
    simp
  · change (∑ i : I, (1:ℝ)) = count (I:=I)
    simp [count]

theorem sqtables (e : ℝ) (u : I) (lo hi : I→ℝ) :
    squares (inputs e u lo hi 0) = 0 ∧
      squares (inputs e u lo hi 1) = e^2 ∧
      squares (inputs e u lo hi 4) = count (I:=I) := by
  constructor
  · change (∑ i : I, (0:ℝ)*0)=0
    simp
  constructor
  · change (∑ i : I, (if i=u then e else 0)*(if i=u then e else 0)) = e^2
    have hh (i : I) : (if i=u then e else 0)*(if i=u then e else 0) =
        if i=u then e^2 else 0 := by by_cases h : i=u <;> simp [h,pow_two]
    simp_rw [hh]
    simp
  · change (∑ i : I, (1:ℝ)*1) = count (I:=I)
    simp [count]

theorem absent_of_positive_subtotal (x : I→ℝ) (h : 0<subtotal x) : absent x=0 := by
  classical
  apply if_neg
  intro hs
  have eq : subtotal x=0 := by simp [subtotal,hs]
  linarith

/-- Only one interpolated square-sum is needed at the middle level.
The other moment equalities follow from the four scalar sum levels. -/
theorem midpoint_attains (e θ : ℝ) (he : 0<e) (he1 : e≤1) (u : I)
    (K : ℝ) (hK : K=count (I:=I)) (hk : 0<K) (ht : θ∈Set.Icc 0 1)
    (lo hi : I→ℝ) (dl : domain e lo) (dh : domain e hi)
    (sl : subtotal lo=middle K e) (sh : subtotal hi=middle K e)
    (sq : (1-θ)*squares lo+θ*squares hi=middle K e*((1+e)/2)) :
    ∃ m n : (Fin 5 × Equiv.Perm I)→ℝ, ∃ x : (Fin 5 × Equiv.Perm I)→I→ℝ,
      prob m ∧ prob n ∧ (∀ j, domain e (x j)) ∧ sameLaw m n x ∧
      expectation m (fun j => absent (x j))-
        expectation n (fun j => absent (x j))=limitWidth K e := by
  let inp := inputs e u lo hi
  have hp := p_prob K e θ hk he ht
  have hq := q_prob K e hk he
  have ha := symProb (I:=I) _ hp
  have hb := symProb (I:=I) _ hq
  obtain ⟨s0,s1,s4⟩ := subtables e u lo hi
  obtain ⟨q0,q1,q4⟩ := sqtables e u lo hi
  have s2 : subtotal (inp 2)=middle K e := sl
  have s3 : subtotal (inp 3)=middle K e := sh
  have sk : subtotal (inp 4)=K := s4.trans hK.symm
  have qk : squares (inp 4)=K := q4.trans hK.symm
  change subtotal (inp 0)=0 at s0
  change subtotal (inp 1)=e at s1
  change squares (inp 0)=0 at q0
  change squares (inp 1)=e^2 at q1
  have hd := (add_pos hk he).ne'
  have mo1 : expectation (p K e θ) (fun j => subtotal (inp j)) =
      expectation (q K e) (fun j => subtotal (inp j)) := by
    rw [p_table,q_table]
    simp only [s0,s1,s2,s3,sk,mul_zero,zero_add]
    unfold middle midWeight
    field_simp [hd]
    <;> ring
  have mo2 : expectation (p K e θ) (fun j => (subtotal (inp j))^2) =
      expectation (q K e) (fun j => (subtotal (inp j))^2) := by
    rw [p_table,q_table]
    simp only [s0,s1,s2,s3,sk,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_add]
    unfold middle midWeight
    field_simp [hd]
    <;> ring
  have moq : expectation (p K e θ) (fun j => squares (inp j)) =
      expectation (q K e) (fun j => squares (inp j)) := by
    rw [p_table,q_table]
    change limitWidth K e*squares (inp 0)+midWeight K e*((1-θ)*squares lo+θ*squares hi)
      = K/(K+e)*squares (inp 1)+e/(K+e)*squares (inp 4)
    rw [q0,q1,qk,sq]
    unfold middle midWeight
    field_simp [hd]
    <;> ring
  refine ⟨sw (p K e θ),sw (q K e),sr inp,ha,hb,
    symDomain e inp (loHi_domain e u lo hi he he1 dl dh),
    (law_iff _ _ _ ha hb).mpr (symMoments _ _ _ mo1 mo2 moq),?_⟩
  rw [invariant_mean _ inp absent absent_inv,invariant_mean _ inp absent absent_inv,p_table,q_table]
  have a0 : absent (inp 0)=1 := if_pos (fun _ => rfl)
  have a1 : absent (inp 1)=0 := absent_of_positive_subtotal _ (s1.symm ▸ he)
  have a2 : absent (inp 2)=0 := absent_of_positive_subtotal _ (s2.symm ▸ by unfold middle; positivity)
  have a3 : absent (inp 3)=0 := absent_of_positive_subtotal _ (s3.symm ▸ by unfold middle; positivity)
  have a4 : absent (inp 4)=0 := absent_of_positive_subtotal _ (sk.symm ▸ hk)
  simp only [a0,a1,a2,a3,a4,mul_one,mul_zero,add_zero,sub_zero]

#print axioms midpoint_attains
end
end HiddenAtom.Many
