import HighPhase

namespace HiddenAtom.Many.High
open scoped BigOperators
noncomputable section

variable {I : Type*} [DecidableEq I] [Fintype I]

def norm (K e s : ℝ) := e*K+gap K e s
def alpha (K e s : ℝ) := e*K/norm K e s
def lowWeight (K e s : ℝ) := K*s*(K-s)/((K-e)*norm K e s)
def highWeight (K e s : ℝ) := e*s*(s-e)/((K-e)*norm K e s)
def weightsL (K e s : ℝ) : Fin 5→ℝ := ![width K e s,0,alpha K e s,0,0]
def weightsR (K e s : ℝ) : Fin 5→ℝ := ![0,lowWeight K e s,0,0,highWeight K e s]

theorem l_table (K e s : ℝ) (f : Fin 5→ℝ) :
    expectation (weightsL K e s) f = width K e s*f 0+alpha K e s*f 2 := by
  simp [expectation,weightsL,Fin.sum_univ_succ]

theorem r_table (K e s : ℝ) (f : Fin 5→ℝ) :
    expectation (weightsR K e s) f = lowWeight K e s*f 1+highWeight K e s*f 4 := by
  simp [expectation,weightsR,Fin.sum_univ_succ]

theorem weight_correct (K e s : ℝ) (he : 0<e) (hes : e≤s) (hsK : s≤K) (heK : e<K) :
    prob (weightsL K e s) ∧ prob (weightsR K e s) := by
  have hK : 0<K := he.trans heK
  have hs : 0<s := he.trans_le hes
  have g0 : 0≤gap K e s := by unfold gap; exact mul_nonneg (sub_nonneg.mpr hes) (sub_nonneg.mpr hsK)
  have n0 : 0<norm K e s := by unfold norm; exact add_pos_of_pos_of_nonneg (mul_pos he hK) g0
  have d0 : 0<K-e := sub_pos.mpr heK
  constructor
  · constructor
    · intro j
      fin_cases j <;> simp [weightsL]
      · unfold width
        exact div_nonneg g0 n0.le
      · unfold alpha
        positivity
    · rw [←show expectation (weightsL K e s) (fun _ => 1) = ∑ j, weightsL K e s j from by simp [expectation]]
      rw [l_table]
      unfold width alpha norm
      rw [mul_one,mul_one,←add_div]
      apply (div_eq_one_iff_eq (by positivity)).mpr
      ring
  · constructor
    · intro j
      fin_cases j <;> simp [weightsR]
      · unfold lowWeight
        exact div_nonneg (mul_nonneg (mul_nonneg hK.le hs.le) (sub_nonneg.mpr hsK)) (by positivity)
      · unfold highWeight
        exact div_nonneg (mul_nonneg (mul_nonneg he.le hs.le) (sub_nonneg.mpr hes)) (by positivity)
    · rw [←show expectation (weightsR K e s) (fun _ => 1) = ∑ j, weightsR K e s j from by simp [expectation]]
      rw [r_table]
      unfold lowWeight highWeight
      rw [mul_one,mul_one,←add_div]
      apply (div_eq_one_iff_eq (by positivity)).mpr
      unfold norm gap
      ring

theorem shifted_attains (u : I) (e K s : ℝ) (he : 0<e) (he1 : e≤1) (hK : K=count (I:=I))
    (hes : e≤s) (hsK : s≤K) (heK : e<K) (r : I→ℝ)
    (dr : domain e r) (sr' : subtotal r=s) (qr : squares r=G K e s) :
    ∃ m n : (Fin 5 × Equiv.Perm I)→ℝ, ∃ x : (Fin 5 × Equiv.Perm I)→I→ℝ,
      prob m ∧ prob n ∧ (∀ j, domain e (x j)) ∧ sameLaw m n x ∧
      expectation m (fun j => absent (x j))-
        expectation n (fun j => absent (x j))=width K e s := by
  let inp := inputs e u r r
  have hKp : 0<K := he.trans heK
  have hsp : 0<s := he.trans_le hes
  have hn0 : 0<norm K e s := by
    unfold norm gap
    exact add_pos_of_pos_of_nonneg (mul_pos he hKp) (mul_nonneg (sub_nonneg.mpr hes) (sub_nonneg.mpr hsK))
  have hde : K-e≠0 := (sub_pos.mpr heK).ne'
  obtain ⟨hp,hq⟩ := weight_correct K e s he hes hsK heK
  obtain ⟨s0,s1,s4⟩ := subtables e u r r
  obtain ⟨q0,q1,q4⟩ := sqtables e u r r
  change subtotal (inp 0)=0 at s0
  change subtotal (inp 1)=e at s1
  change squares (inp 0)=0 at q0
  change squares (inp 1)=e^2 at q1
  have s2 : subtotal (inp 2)=s := sr'
  have q2 : squares (inp 2)=G K e s := qr
  have sk : subtotal (inp 4)=K := s4.trans hK.symm
  have qk : squares (inp 4)=K := q4.trans hK.symm
  have a1 : expectation (weightsL K e s) (fun j => subtotal (inp j)) =
      expectation (weightsR K e s) (fun j => subtotal (inp j)) := by
    rw [l_table,r_table]
    simp only [s0,s1,s2,sk,mul_zero,zero_add]
    unfold alpha lowWeight highWeight
    field_simp [hde,hn0.ne']
    <;> ring
  have a2 : expectation (weightsL K e s) (fun j => (subtotal (inp j))^2) =
      expectation (weightsR K e s) (fun j => (subtotal (inp j))^2) := by
    rw [l_table,r_table]
    simp only [s0,s1,s2,sk,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_add]
    unfold alpha lowWeight highWeight
    field_simp [hde,hn0.ne']
    <;> ring
  have aq : expectation (weightsL K e s) (fun j => squares (inp j)) =
      expectation (weightsR K e s) (fun j => squares (inp j)) := by
    rw [l_table,r_table]
    simp only [q0,q1,q2,qk,mul_zero,zero_add]
    unfold alpha lowWeight highWeight G
    field_simp [hde,hn0.ne']
    <;> ring
  have ha := symProb (I:=I) _ hp
  have hb := symProb (I:=I) _ hq
  refine ⟨sw (weightsL K e s),sw (weightsR K e s),sr inp,ha,hb,
    symDomain e inp (loHi_domain e u r r he he1 dr dr),
    (law_iff _ _ _ ha hb).mpr (symMoments _ _ _ a1 a2 aq),?_⟩
  rw [invariant_mean _ inp absent absent_inv,invariant_mean _ inp absent absent_inv,l_table,r_table]
  have b0 : absent (inp 0)=1 := if_pos (fun _ => rfl)
  have b1 : absent (inp 1)=0 := absent_of_positive_subtotal _ (s1.symm ▸ he)
  have b2 : absent (inp 2)=0 := absent_of_positive_subtotal _ (s2.symm ▸ hsp)
  have b4 : absent (inp 4)=0 := absent_of_positive_subtotal _ (sk.symm ▸ hKp)
  simp only [b0,b1,b2,b4,mul_one,mul_zero,add_zero,sub_zero]

def packed (h : ℕ) (x : ℝ) : EvenMethods h→ℝ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => x) (fun _ => 0))

theorem packed_subtotal (h : ℕ) (x : ℝ) :
    subtotal (packed h x)=((h:ℝ)+1)+x := by
  simp [subtotal,packed,Fintype.sum_sum_type]
  ring

theorem packed_squares (h : ℕ) (x : ℝ) :
    squares (packed h x)=((h:ℝ)+1)+x^2 := by
  simp [squares,packed,Fintype.sum_sum_type]
  ring

theorem packed_domain (h : ℕ) (e x : ℝ) (he1 : e≤1) (hx0 : 0≤x) (hx1 : x≤1) :
    domain e (packed h x) := by
  constructor
  · rintro (i|(u|j))
    all_goals simp only [packed,Sum.elim_inl,Sum.elim_inr]; constructor <;> linarith
  · exact Or.inr ⟨.inl (.inl ()),he1⟩

#print axioms shifted_attains
end
end HiddenAtom.Many.High
