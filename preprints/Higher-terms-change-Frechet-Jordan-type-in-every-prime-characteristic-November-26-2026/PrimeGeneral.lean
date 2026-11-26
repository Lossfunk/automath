import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace PrimeGeneral
open MvPolynomial Finset
open scoped BigOperators

variable {F : Type*} [CommRing F]

abbrev P (F : Type*) [CommRing F] := MvPolynomial Bool F
noncomputable abbrev Xp : (P F) := X false
noncomputable abbrev Yp : (P F) := X true

noncomputable def rectIdeal (m n : ℕ) : Ideal (P F) := Ideal.span ({Xp^m,Yp^n} : Set (P F))
abbrev Rect (F : Type*) [CommRing F] (m n : ℕ) := (P F) ⧸ rectIdeal (F:=F) m n

noncomputable def mon (i j : ℕ) : (P F) := Xp^i * Yp^j
noncomputable def degAt (i j : ℕ) : Bool →₀ ℕ := Finsupp.single false i + Finsupp.single true j

lemma mon_eq (i j : ℕ) : mon (F:=F) i j = monomial (degAt i j) (1 : F) := by
  rw [mon,degAt,X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul,mul_one]

lemma degAt_false (i j : ℕ) : degAt i j false = i := by simp [degAt]
lemma degAt_true (i j : ℕ) : degAt i j true = j := by simp [degAt]

theorem coeff_vanish_ideal {m n i j : ℕ} (him : i<m) (hjn : j<n)
    {f : (P F)} (hf : f ∈ rectIdeal (F:=F) m n) : coeff (degAt i j) f = 0 := by
  obtain ⟨c,d,he⟩ := Ideal.mem_span_pair.mp hf
  rw [←he,coeff_add]
  have hl : ¬ Finsupp.single false m ≤ degAt i j := by
    intro h
    have t := h false
    simp [degAt] at t
    omega
  have hr : ¬ Finsupp.single true n ≤ degAt i j := by
    intro h
    have t := h true
    simp [degAt] at t
    omega
  rw [X_pow_eq_monomial,X_pow_eq_monomial,coeff_mul_monomial',coeff_mul_monomial',if_neg hl,if_neg hr,zero_add]

noncomputable def q (m n : ℕ) : (P F) →+* Rect F m n := Ideal.Quotient.mk _

lemma q_xpow (m n : ℕ) : q (F:=F) m n (Xp^m)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr
  (Ideal.subset_span (by simp))
lemma q_ypow (m n : ℕ) : q (F:=F) m n (Yp^n)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr
  (Ideal.subset_span (by simp))

lemma q_mon_zero (m n i j : ℕ) (h : (m ≤ i) ∨ (n ≤ j)) : q (F:=F) m n (mon i j)=0 := by
  rcases h with h|h
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [mon,pow_add,map_mul,map_mul,q_xpow,zero_mul,zero_mul]
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [mon,pow_add,map_mul,map_mul,q_ypow,zero_mul,mul_zero]

lemma coeff_mon (i j a b : ℕ) :
    coeff (degAt i j) (mon (F:=F) a b) = if a=i ∧ b=j then 1 else 0 := by
  rw [mon_eq,coeff_monomial]
  have he : degAt a b = degAt i j ↔ a=i ∧ b=j := by
    constructor
    · intro h
      have e := congrArg (fun f : Bool →₀ ℕ => f false) h
      have d := congrArg (fun f : Bool →₀ ℕ => f true) h
      exact ⟨by simpa only [degAt_false] using e,by simpa only [degAt_true] using d⟩
    · rintro ⟨rfl,rfl⟩; rfl
  simp [he,eq_comm]

noncomputable def geom (d : ℕ) : (P F) := ∑ i ∈ range (d+1), mon i (d-i)


lemma mon_mul_mon (a b c d : ℕ) :
    mon (F:=F) a b * mon c d = mon (a+c) (b+d) := by
  simp only [mon,pow_add]
  ring

lemma geom_succ (d : ℕ) : geom (F:=F) (d+1) = Yp * geom d + Xp^(d+1) := by
  unfold geom
  rw [Finset.sum_range_succ, Finset.mul_sum]
  have e : ∀ i ∈ range (d+1), mon (F:=F) i (d+1-i) = Yp*mon i (d-i) := by
    intro i hi
    have h : d+1-i = (d-i)+1 := by have := mem_range.mp hi; omega
    rw [h]
    simp only [mon,pow_succ]
    ring
  rw [Finset.sum_congr rfl e]
  simp [mon]

lemma sub_mul_geom (d : ℕ) : (Xp-Yp) * geom (F:=F) d = Xp^(d+1)-Yp^(d+1) := by
  induction d with
  | zero => simp [geom,mon]
  | succ d ih =>
    rw [geom_succ]
    have h : (Xp-Yp) * (Yp*geom (F:=F) d + Xp^(d+1)) =
      Yp*((Xp-Yp)*geom d)+(Xp-Yp)*Xp^(d+1) := by ring
    rw [h,ih,pow_succ Xp (d+1),pow_succ Yp (d+1)]
    ring

lemma geom_coeff (d a b : ℕ) :
    coeff (degAt a b) (geom (F:=F) d) = if a+b=d then 1 else 0 := by
  classical
  unfold geom
  rw [coeff_sum]
  simp_rw [coeff_mon]
  by_cases e : a+b=d
  · have he (i : ℕ) : (i=a ∧ d-i=b) ↔ i=a := by
      constructor
      · exact And.left
      · intro h; subst i; exact ⟨rfl,by omega⟩
    simp_rw [he]
    simp [e,show a<d+1 by omega]
  · have hz : ∀ i ∈ range (d+1), ¬(i=a ∧ d-i=b) := by
      intro i hi h
      have hh := mem_range.mp hi
      omega
    rw [Finset.sum_eq_zero (fun i hi => if_neg (hz i hi)),if_neg e]

lemma coeff_mul_mon (f : P F) (a b s t : ℕ) :
    coeff (degAt a b) (mon s t * f) =
      if s≤a ∧ t≤b then coeff (degAt (a-s) (b-t)) f else 0 := by
  have h : degAt s t ≤ degAt a b ↔ s≤a ∧ t≤b := by
    constructor
    · intro hh
      exact ⟨by simpa only [degAt_false] using hh false,
        by simpa only [degAt_true] using hh true⟩
    · intro hh i
      cases i
      · simpa only [degAt_false] using hh.1
      · simpa only [degAt_true] using hh.2
  have ee : degAt a b - degAt s t = degAt (a-s) (b-t) := by
    ext i
    cases i <;> simp [Finsupp.tsub_apply,degAt_false,degAt_true]
  rw [mon_eq,coeff_monomial_mul']
  simp [h,ee]


lemma geom_pow_char (p : ℕ) [Fact p.Prime] [CharP (P F) p] (d : ℕ) :
    (geom (F:=F) d)^p = ∑ i ∈ range (d+1), mon (F:=F) (i*p) ((d-i)*p) := by
  unfold geom
  change frobenius (P F) p (∑ i ∈ range (d+1), mon (F:=F) i (d-i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (mon (F:=F) i (d-i))^p = _
  simp only [mon,mul_pow,pow_mul]

lemma coeff_geom_pow_mul_geom (p d e a b : ℕ) [Fact p.Prime] [CharP (P F) p] :
    coeff (degAt a b) ((geom (F:=F) d)^p * geom e) =
      ∑ i ∈ range (d+1), if i*p≤a ∧ (d-i)*p≤b then
        if (a-i*p)+(b-(d-i)*p)=e then 1 else 0 else 0 := by
  rw [geom_pow_char,Finset.sum_mul,coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_mul_mon,geom_coeff]

lemma coeff_geom_pow (p d a b : ℕ) [Fact p.Prime] [CharP (P F) p] :
    coeff (degAt a b) ((geom (F:=F) d)^p) =
      ∑ i ∈ range (d+1), if i*p=a ∧ (d-i)*p=b then 1 else 0 := by
  rw [geom_pow_char,coeff_sum]
  simp_rw [coeff_mon]

section Characteristic
variable [IsDomain F] (p : ℕ) [Fact p.Prime] [CharP F p]

local instance : CharP (P F) p where
  cast_eq_zero_iff n := by
    rw [← CharP.cast_eq_zero_iff F p n, ← map_natCast (C : F →+* P F),
      map_eq_zero_iff _ (C_injective Bool F)]

lemma x_sub_y_ne_zero : (Xp - Yp : P F) ≠ 0 := by
  intro h
  have e := congrArg (coeff (degAt 1 0)) (sub_eq_zero.mp h)
  have hx : (Xp : P F)=mon 1 0 := by simp [mon]
  have hy : (Yp : P F)=mon 0 1 := by simp [mon]
  rw [hx,hy,coeff_mon,coeff_mon] at e
  simp at e

lemma geom_prime_square :
    geom (F:=F) (p^2-1) = (Xp-Yp)^(p^2-1) := by
  have hp := (Fact.out : p.Prime).two_le
  have hpos : 0 < p^2 := by positivity
  have he : p^2-1+1 = p^2 := by omega
  apply mul_left_cancel₀ (x_sub_y_ne_zero (F:=F))
  rw [sub_mul_geom,he,← pow_succ',he,sub_pow_char_pow (p:=p) _ _ 2]

noncomputable def A : P F := geom (p^2-1)
noncomputable def B : P F := geom (p^2+p-1)
abbrev Side := p^3

lemma A_zero : (q (F:=F) (Side p) (Side p) (A p))^(p+1) = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have he : p^3 ≤ (p^2-1)*(p+1) := by
    have hx : (p^2-1)*p = p^3-p := by rw [Nat.sub_mul]; congr 1 <;> ring
    rw [Nat.mul_succ,hx]
    have H : 2*p≤p^2 := by simpa [pow_two,mul_comm] using Nat.mul_le_mul_left p hp
    have hy : p ≤ p^3 := by
      calc p ≤ p^2 := by omega
           _ ≤ p^3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le he
  rw [←map_pow,A,geom_prime_square,←pow_mul,hr,pow_add,sub_pow_char_pow (p:=p) _ _ 3,
    map_mul,map_sub,q_xpow,q_ypow,sub_self,zero_mul]

lemma number_facts :
    2≤p ∧ p+1<p^2 ∧ (p^2-1)*p=p^3-p ∧
      ((p^2-1)*p)+(p^2+p-1)=p^2+(p^3-1) := by
  have hp : 2≤p := (Fact.out : p.Prime).two_le
  have H : 2*p≤p^2 := by simpa [pow_two,mul_comm] using Nat.mul_le_mul_left p hp
  have hs : p≤p^3 := by
    calc p ≤ p^2 := by omega
         _ ≤ p^3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have he : (p^2-1)*p=p^3-p := by rw [Nat.sub_mul]; congr 1 <;> ring
  exact ⟨hp,by omega,he,by omega⟩

lemma A_pow_nonzero : (q (F:=F) (Side p) (Side p) (A p))^p ≠ 0 := by
  obtain ⟨hp,_,hscale,_⟩ := number_facts p
  have hs : 0<p^3 := by positivity
  have hinside : (p^2-1)*p < p^3 := by
    have hle : p≤p^3 := by
      calc p ≤ p^2 := by nlinarith [Nat.mul_le_mul_left p hp]
           _ ≤ p^3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [←map_pow,A]
  intro hz
  have h := coeff_vanish_ideal hs hinside (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  rw [coeff_geom_pow] at h
  have hcond (i : ℕ) :
      (i*p=0 ∧ (p^2-1-i)*p=(p^2-1)*p) ↔ i=0 := by
    constructor
    · intro a
      have ht : p≠0 := by omega
      exact (Nat.mul_eq_zero.mp a.1).resolve_right ht
    · rintro rfl; simp
  simp_rw [hcond] at h
  simp [show 0<p^2-1+1 by omega] at h

lemma middle_coeff : coeff (degAt (p^2) (p^3-1)) ((A (F:=F) p)^p * B p)=1 := by
  obtain ⟨hp,hp₂,hscale,hdegree⟩ := number_facts p
  have hle : p≤p^3 := by
    calc p ≤ p^2 := by omega
         _ ≤ p^3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  rw [A,B,coeff_geom_pow_mul_geom]
  have h (i : ℕ) (hi : i∈range (p^2-1+1)) :
      (if i*p≤p^2 ∧ (p^2-1-i)*p≤p^3-1 then
        if (p^2-i*p)+(p^3-1-(p^2-1-i)*p)=p^2+p-1 then (1:F) else 0 else 0) =
      if i∈range (p+1) then 1 else 0 := by
    have hr : (p^2-1-i)*p ≤ p^3-1 := by
      have hh := Nat.mul_le_mul_right p (Nat.sub_le (p^2-1) i)
      omega
    have hleft : i*p≤p^2 ↔ i<p+1 := by
      rw [pow_two]
      exact ⟨fun a=>Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_right a (by omega)),
        fun a=>Nat.mul_le_mul_right p (Nat.le_of_lt_succ a)⟩
    by_cases e:i<p+1
    · have hs : (p^2-1-i)*p=(p^2-1)*p-i*p := Nat.sub_mul ..
      have hh : i*p≤(p^2-1)*p := Nat.mul_le_mul_right p (by have := mem_range.mp hi; omega)
      have hz := hleft.mpr e
      have H : (p^2-i*p)+(p^3-1-(p^2-1-i)*p)=p^2+p-1 := by omega
      simp [hz,hr,H,e]
    · have hz : ¬ i*p≤p^2 := fun h=>e (hleft.mp h)
      simp [hz,e]
  rw [Finset.sum_congr rfl h,←Finset.sum_filter]
  have hh : (range (p^2-1+1)).filter (fun i=>i∈range (p+1)) = range (p+1) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [hh]
  simp [Nat.cast_succ,CharP.cast_eq_zero F p]


lemma other_coeff_zero (d e a b : ℕ) (hdegree : d*p+e≠a+b) :
    coeff (degAt a b) ((geom (F:=F) d)^p * geom e)=0 := by
  rw [coeff_geom_pow_mul_geom]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases h : i*p≤a ∧ (d-i)*p≤b
  · have he : (d-i)*p = d*p-i*p := Nat.sub_mul ..
    have hb : i*p≤d*p := Nat.mul_le_mul_right p (by have := mem_range.mp hi; omega)
    have h' : (a-i*p)+(b-(d-i)*p) ≠ e := by obtain ⟨ha,hc⟩ := h; omega
    simp [h,h']
  · simp [h]

lemma perturb_pow_nonzero :
    (q (F:=F) (Side p) (Side p) (A p+B p))^(p+1)≠0 := by
  obtain ⟨hp,hp₂,hscale,hdegree⟩ := number_facts p
  have hlead : p^2 < p^3 := by
    rw [pow_succ]
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (show 1<p by omega) (show 0<p^2 by positivity)
  have hlarge : p^2+p-1 = (p^2-1)+p := by omega
  have hBscale : (p^2+p-1)*p=(p^2-1)*p+p*p := by rw [hlarge,Nat.add_mul]
  have hpp : p<p*p := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (show 1<p by omega) (show 0<p by omega)
  have hc : (A (F:=F) p+B p)^(p+1) =
      (A p)^p*A p+(A p)^p*B p+((B p)^p*A p+(B p)^p*B p) := by
    rw [pow_succ,add_pow_char _ _ p]
    ring
  have hzeroA :
      coeff (degAt (p^2) (p^3-1)) ((A (F:=F) p)^p*A p)=0 :=
    other_coeff_zero p _ _ _ _ (by omega)
  have hzeroBA :
      coeff (degAt (p^2) (p^3-1)) ((B (F:=F) p)^p*A p)=0 :=
    other_coeff_zero p _ _ _ _ (by omega)
  have hzeroB :
      coeff (degAt (p^2) (p^3-1)) ((B (F:=F) p)^p*B p)=0 :=
    other_coeff_zero p _ _ _ _ (by omega)
  rw [←map_pow]
  intro hz
  have hh := coeff_vanish_ideal hlead (show p^3-1<p^3 by omega)
    (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  rw [hc,coeff_add,coeff_add,coeff_add,hzeroA,hzeroBA,hzeroB,middle_coeff] at hh
  simp at hh

theorem geom_nilpotent (m n d : ℕ) (hd : 0<d) :
    IsNilpotent (q (F:=F) m n (geom d)) := by
  have hx : IsNilpotent (q (F:=F) m n Xp) := ⟨m,by rw [←map_pow,q_xpow]⟩
  have hy : IsNilpotent (q (F:=F) m n Yp) := ⟨n,by rw [←map_pow,q_ypow]⟩
  rw [geom,map_sum]
  apply isNilpotent_sum
  intro i hi
  rw [mon,map_mul,map_pow,map_pow]
  by_cases e:i=0
  · apply (Commute.all _ _).isNilpotent_mul_right
    exact hy.pow_of_pos (by omega)
  · apply (Commute.all _ _).isNilpotent_mul_left
    exact hx.pow_of_pos (by omega)

theorem prime_square_counterexample :
    (q (F:=F) (Side p) (Side p) (A p))^p ≠ 0 ∧
    (q (F:=F) (Side p) (Side p) (A p))^(p+1) = 0 ∧
    (q (F:=F) (Side p) (Side p) (A p+B p))^(p+1) ≠ 0 ∧
    IsNilpotent (q (F:=F) (Side p) (Side p) (A p+B p)) := by
  have hp := (number_facts p).1
  have hpp := (number_facts p).2.1
  refine ⟨A_pow_nonzero p,A_zero p,perturb_pow_nonzero p,?_⟩
  rw [map_add]
  exact (Commute.all _ _).isNilpotent_add
    (geom_nilpotent _ _ _ (by omega)) (geom_nilpotent _ _ _ (by omega))

lemma B_factor :
    B (F:=F) p = (Xp-Yp)^(p-1)*(geom p)^p := by
  have hp := (number_facts p).1
  have e : p^2+p-1+1=(p+1)*p := by rw [Nat.add_mul,pow_two,one_mul]; omega
  apply mul_left_cancel₀ (x_sub_y_ne_zero (F:=F))
  rw [B,sub_mul_geom,e]
  rw [show (Xp-Yp) * ((Xp-Yp)^(p-1)*geom (F:=F) p^p) =
        (Xp-Yp)^p*geom (F:=F) p^p by
        rw [← mul_assoc,← pow_succ',show p-1+1=p by omega]]
  rw [← mul_pow,sub_mul_geom,sub_pow_char (p:=p),← pow_mul,← pow_mul]

lemma q_diff_ge_side_zero (k : ℕ) (hk : p^3≤k) :
    q (F:=F) (Side p) (Side p) ((Xp-Yp)^k)=0 := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hk
  rw [hr,pow_add,sub_pow_char_pow (p:=p) _ _ 3,map_mul,map_sub,q_xpow,q_ypow,sub_self,zero_mul]

lemma q_x_ge_side_zero (k : ℕ) (hk : p^3≤k) :
    q (F:=F) (Side p) (Side p) (Xp^k)=0 := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hk
  rw [hr,pow_add,map_mul,q_xpow,zero_mul]

lemma q_y_ge_side_zero (k : ℕ) (hk : p^3≤k) :
    q (F:=F) (Side p) (Side p) (Yp^k)=0 := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hk
  rw [hr,pow_add,map_mul,q_ypow,zero_mul]

lemma q_sub_mul_geom_pow_zero :
    q (F:=F) (Side p) (Side p) (((Xp-Yp)*geom p)^(p^2))=0 := by
  have h : p^3 ≤ (p+1)*p^2 := by
    rw [Nat.add_mul,pow_succ p 2,mul_comm (p^2) p]
    omega
  rw [sub_mul_geom,sub_pow_char_pow (p:=p) _ _ 2,←pow_mul,←pow_mul,map_sub,
    q_x_ge_side_zero p _ h,q_y_ge_side_zero p _ h,sub_self]

theorem perturb_pow_next_zero :
    (q (F:=F) (Side p) (Side p) (A p+B p))^(p+2)=0 := by
  obtain ⟨hp,hp₂,hscale,_⟩ := number_facts p
  let D : P F := Xp-Yp
  let U : P F := D^(p^2-p)+geom p^p
  have ha : A (F:=F) p=D^(p^2-1) := geom_prime_square p
  have hb : B (F:=F) p=D^(p-1)*geom p^p := B_factor p
  have hall : A (F:=F) p+B p = D^(p-1)*U := by
    rw [ha,hb]
    dsimp [U]
    rw [mul_add,←pow_add,show p-1+(p^2-p)=p^2-1 by omega]
  have hpartA : q (F:=F) (Side p) (Side p) ((A p)^p*(A p+B p)^2)=0 := by
    rw [hall,ha,mul_pow,←pow_mul,←pow_mul,←mul_assoc,←pow_add,map_mul]
    have hkill : p^3≤(p^2-1)*p+(p-1)*2 := by omega
    rw [q_diff_ge_side_zero p _ hkill,zero_mul]
  have hs : (p-1)*p+(p-1)*2=p^2+p-2 := by
    rw [Nat.sub_mul,Nat.sub_mul,pow_two,one_mul,one_mul]
    have h1 : p≤p*p := by simpa [pow_two] using (show p≤p^2 by omega)
    omega
  have hpartB : q (F:=F) (Side p) (Side p) ((B p)^p*(A p+B p)^2)=0 := by
    have he : (B (F:=F) p)^p*(A p+B p)^2 =
      D^(p-2)*(D*geom p)^(p^2)*U^2 := by
      rw [hall,hb]
      simp only [mul_pow,←pow_mul,show p*p=p^2 by ring]
      calc
        _ = (D^((p-1)*p+(p-1)*2)) * geom p^(p^2) * U^2 := by rw [pow_add]; ring
        _ = D^(p-2)*(D^(p^2)*geom p^(p^2))*U^2 := by
          rw [hs,←mul_assoc,←pow_add,show p-2+p^2=p^2+p-2 by omega]
    rw [he,map_mul,map_mul,q_sub_mul_geom_pow_zero p,mul_zero,zero_mul]
  rw [←map_pow,pow_add,add_pow_char _ _ p,add_mul,map_add,hpartA,hpartB,zero_add]

theorem prime_square_exact_indices :
    (q (F:=F) (Side p) (Side p) (A p))^p ≠ 0 ∧
    (q (F:=F) (Side p) (Side p) (A p))^(p+1) = 0 ∧
    (q (F:=F) (Side p) (Side p) (A p+B p))^(p+1) ≠ 0 ∧
    (q (F:=F) (Side p) (Side p) (A p+B p))^(p+2) = 0 :=
  ⟨A_pow_nonzero p,A_zero p,perturb_pow_nonzero p,perturb_pow_next_zero p⟩

#print axioms prime_square_exact_indices
end Characteristic
end PrimeGeneral
