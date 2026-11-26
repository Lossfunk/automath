import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace BigStickAllWidths

abbrev State (b : ℕ) := Fin (2*b+1)

def reflect {b : ℕ} (x : State b) : State b :=
  ⟨2*b-x.val, by omega⟩

def centre (b : ℕ) : State b := ⟨b, by omega⟩

def left {b : ℕ} (x : State b) : State b := ⟨x.val-1, by omega⟩

def right {b : ℕ} (x : State b) : State b :=
  ⟨min (x.val+1) (2*b), by omega⟩

def radius {b : ℕ} (x : State b) : ℕ := max (x.val-b) (b-x.val)

noncomputable def up {b : ℕ} (x : State b) : ℝ :=
  if x.val=0 then 1 else if x.val=2*b then 0 else 1/2

noncomputable def massWeight {b : ℕ} (x : State b) : ℝ :=
  if x.val=0 ∨ x.val=2*b then 1 else 2

noncomputable def Kp {b : ℕ} (x y : State b) : ℝ :=
  if y=right x then up x else 0

noncomputable def Km {b : ℕ} (x y : State b) : ℝ :=
  if y=left x then 1-up x else 0

noncomputable def K {b : ℕ} (x y : State b) : ℝ := Kp x y+Km x y

noncomputable def step {b : ℕ} (f : State b → ℝ) (x : State b) : ℝ :=
  ∑ y, K x y*f y

noncomputable def signedStep {b : ℕ} (f : State b → ℝ) (x : State b) : ℝ :=
  ∑ y, (Kp x y-Km x y)*f y

noncomputable def evolve {b : ℕ} (f : State b → ℝ) : ℕ → State b → ℝ
  | 0 => f
  | n+1 => step (evolve f n)

theorem up_nonneg {b : ℕ} (x : State b) : 0 ≤ up x := by
  unfold up
  split_ifs <;> norm_num

theorem up_le_one {b : ℕ} (x : State b) : up x ≤ 1 := by
  unfold up
  split_ifs <;> norm_num

theorem kp_nn {b : ℕ} (x y : State b) : 0 ≤ Kp x y := by
  unfold Kp
  split
  · exact up_nonneg _
  · rfl

theorem km_nn {b : ℕ} (x y : State b) : 0 ≤ Km x y := by
  unfold Km
  split
  · exact sub_nonneg.mpr (up_le_one _)
  · rfl

theorem k_nn {b : ℕ} (x y : State b) : 0 ≤ K x y :=
  add_nonneg (kp_nn _ _) (km_nn _ _)

theorem row_sum {b : ℕ} (x : State b) : ∑ y, K x y = 1 := by
  simp [K,Kp,Km,Finset.sum_add_distrib]

theorem step_eq {b : ℕ} (f : State b → ℝ) (x : State b) :
    step f x = up x*f (right x)+(1-up x)*f (left x) := by
  unfold step K Kp Km
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  simp

theorem signedStep_eq {b : ℕ} (f : State b → ℝ) (x : State b) :
    signedStep f x = up x*f (right x)-(1-up x)*f (left x) := by
  unfold signedStep Kp Km
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
  simp

theorem reflect_invol {b : ℕ} (x : State b) : reflect (reflect x) = x := by
  apply Fin.ext
  simp only [reflect]
  omega

theorem reflect_left {b : ℕ} (x : State b) : reflect (left x) = right (reflect x) := by
  apply Fin.ext
  simp only [reflect,left,right]
  omega

theorem reflect_right {b : ℕ} (x : State b) : reflect (right x) = left (reflect x) := by
  apply Fin.ext
  simp only [reflect,left,right]
  omega

theorem reflect_up {b : ℕ} (hb : 0 < b) (x : State b) : up (reflect x) = 1-up x := by
  by_cases h0 : x.val=0
  · have hr0 : (reflect x).val ≠ 0 := by simp [reflect,h0]; omega
    have hr2 : (reflect x).val = 2*b := by simp [reflect,h0]
    simp [up,h0,hr0,hr2,hb.ne']
  by_cases h2 : x.val=2*b
  · have hr0 : (reflect x).val = 0 := by simp [reflect,h2]
    simp [up,h0,h2,hr0,hb.ne']
  have hr0 : (reflect x).val ≠ 0 := by simp only [reflect]; omega
  have hr2 : (reflect x).val ≠ 2*b := by simp only [reflect]; omega
  norm_num [up,h0,h2,hr0,hr2]

theorem weight_pos {b : ℕ} (x : State b) : 0 < massWeight x := by
  unfold massWeight
  split <;> norm_num

theorem reflect_weight {b : ℕ} (x : State b) : massWeight (reflect x) = massWeight x := by
  have h : (reflect x).val=0 ∨ (reflect x).val=2*b ↔ x.val=0 ∨ x.val=2*b := by
    simp only [reflect]
    omega
  simp only [massWeight,h]

theorem forward_flow {b : ℕ} (_hb : 0 < b) (x : State b) (hx : x.val < 2*b) :
    massWeight x*up x=1 := by
  have hx' : x.val ≠ 2*b := by omega
  by_cases h : x.val=0 <;> norm_num [massWeight,up,h,hx']

theorem backward_flow {b : ℕ} (hb : 0 < b) (x : State b) (hx : 0 < x.val) :
    massWeight x*(1-up x)=1 := by
  have hx' : x.val ≠ 0 := by omega
  by_cases h : x.val=2*b <;> norm_num [massWeight,up,h,hx',hb.ne']

theorem kp_flow {b : ℕ} (hb : 0 < b) (x y : State b) :
    massWeight x*Kp x y = if y.val=x.val+1 then 1 else 0 := by
  by_cases hx : x.val<2*b
  · have hr : (right x).val = x.val+1 := by simp [right]; omega
    have he : y=right x ↔ y.val=x.val+1 := by rw [← hr, Fin.ext_iff]
    by_cases hy : y.val=x.val+1
    · rw [if_pos hy, Kp, if_pos (he.mpr hy), forward_flow hb x hx]
    · rw [if_neg hy, Kp, if_neg (mt he.mp hy), mul_zero]
  · have hx' : x.val = 2*b := by omega
    have h0 : x.val ≠ 0 := by omega
    have hy : y.val ≠ x.val+1 := by omega
    rw [if_neg hy, Kp]
    split <;> simp [up,hx',h0,hb.ne']

theorem km_flow {b : ℕ} (hb : 0 < b) (x y : State b) :
    massWeight x*Km x y = if x.val=y.val+1 then 1 else 0 := by
  by_cases hx : 0<x.val
  · have hr : x.val = (left x).val+1 := by simp [left]; omega
    have he : y=left x ↔ x.val=y.val+1 := by rw [hr, Fin.ext_iff]; omega
    by_cases hy : x.val=y.val+1
    · rw [if_pos hy, Km, if_pos (he.mpr hy), backward_flow hb x hx]
    · rw [if_neg hy, Km, if_neg (mt he.mp hy), mul_zero]
  · have hx' : x.val=0 := by omega
    have hy : x.val ≠ y.val+1 := by omega
    simp [Km,up,hx',hy]

theorem detailed_plus {b : ℕ} (hb : 0 < b) (x y : State b) :
    massWeight x*Kp x y = massWeight y*Km y x := by
  rw [kp_flow hb,km_flow hb]

theorem detailed_minus {b : ℕ} (hb : 0 < b) (x y : State b) :
    massWeight x*Km x y = massWeight y*Kp y x := by
  rw [km_flow hb,kp_flow hb]

theorem detailed {b : ℕ} (hb : 0 < b) (x y : State b) :
    massWeight x*K x y = massWeight y*K y x := by
  simp only [K,mul_add]
  rw [detailed_plus hb x y, detailed_minus hb x y]
  ring

theorem support_neighbor {b : ℕ} (hb : 0 < b) (x y : State b) (h : K x y ≠ 0) :
    y.val=x.val+1 ∨ x.val=y.val+1 := by
  by_contra! hv
  have h0 : massWeight x*K x y = 0 := by
    rw [K,mul_add,kp_flow hb,km_flow hb,if_neg hv.1,if_neg hv.2,zero_add]
  exact h ((mul_eq_zero.mp h0).resolve_left (weight_pos x).ne')

#print axioms detailed

def EvenF {b : ℕ} (f : State b → ℝ) := ∀ x, f (reflect x)=f x
def OddF {b : ℕ} (f : State b → ℝ) := ∀ x, f (reflect x)= -f x
def SameParity {b : ℕ} (x y : State b) := x.val%2=y.val%2
def ParMono {b : ℕ} (f : State b → ℝ) :=
  ∀ x y, SameParity x y → x.val≤y.val → f x≤f y
def RadAnti {b : ℕ} (f : State b → ℝ) :=
  ∀ x y, SameParity x y → radius x≤radius y → f y≤f x

theorem radius_parity {b : ℕ} (x : State b) :
    radius x%2=(x.val+b)%2 := by
  unfold radius
  omega

theorem same_radius {b : ℕ} (x y : State b) (he : radius x=radius y) :
    y=x ∨ y=reflect x := by
  simp only [Fin.ext_iff,reflect]
  unfold radius at he
  omega

theorem radius_neighbor {b : ℕ} (x y : State b) (h : y.val=x.val+1 ∨ x.val=y.val+1) :
    radius x≤radius y+1 ∧ radius y≤radius x+1 := by
  unfold radius
  omega

theorem step_even {b : ℕ} (hb : 0<b) {f : State b → ℝ} (he : EvenF f) :
    EvenF (step f) := by
  intro x
  rw [step_eq,step_eq,reflect_up hb,← reflect_left,← reflect_right,he,he]
  ring

theorem step_odd {b : ℕ} (hb : 0<b) {f : State b → ℝ} (he : OddF f) :
    OddF (step f) := by
  intro x
  rw [step_eq,step_eq,reflect_up hb,← reflect_left,← reflect_right,he,he]
  ring

theorem step_le_of_support {b : ℕ} {f : State b → ℝ} {x : State b} {c : ℝ}
    (hs : ∀ z, K x z≠0 → f z≤c) : step f x ≤ c := by
  unfold step
  calc
    _ ≤ ∑ z, K x z*c := Finset.sum_le_sum fun z _ => by
      by_cases h : K x z=0
      · simp [h]
      · exact mul_le_mul_of_nonneg_left (hs z h) (k_nn _ _)
    _ = c := by rw [← Finset.sum_mul,row_sum,one_mul]

theorem le_step_of_support {b : ℕ} {f : State b → ℝ} {x : State b} {c : ℝ}
    (hs : ∀ z, K x z≠0 → c≤f z) : c ≤ step f x := by
  unfold step
  calc
    c = ∑ z, K x z*c := by rw [← Finset.sum_mul,row_sum,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun z _ => by
      by_cases h : K x z=0
      · simp [h]
      · exact mul_le_mul_of_nonneg_left (hs z h) (k_nn _ _)

theorem compare_steps {b : ℕ} {f : State b → ℝ} {x y : State b}
    (hs : ∀ a z, K x a≠0 → K y z≠0 → f a≤f z) : step f x ≤ step f y :=
  step_le_of_support fun a ha => le_step_of_support fun z hz => hs a z ha hz

theorem step_parMono {b : ℕ} (hb : 0<b) {f : State b → ℝ} (hf : ParMono f) :
    ParMono (step f) := by
  intro x y hp hl
  by_cases he : x=y
  · subst y; exact le_rfl
  have hxy : x.val≠y.val := mt Fin.ext he
  apply compare_steps
  intro a z ha hz
  have haa := support_neighbor hb x a ha
  have hzz := support_neighbor hb y z hz
  unfold SameParity at hp
  apply hf
  · unfold SameParity; omega
  · omega

theorem step_radAnti {b : ℕ} (hb : 0<b) {f : State b → ℝ} (he : EvenF f)
    (hf : RadAnti f) : RadAnti (step f) := by
  intro x y hp hr
  by_cases heq : radius x=radius y
  · rcases same_radius x y heq with rfl | hy
    · exact le_rfl
    · rw [hy,step_even hb he]
  have hgap : radius x+2≤radius y := by
    have hpx := radius_parity x
    have hpy := radius_parity y
    unfold SameParity at hp
    omega
  apply compare_steps
  intro a z ha hz
  have haa := support_neighbor hb y a ha
  have hzz := support_neighbor hb x z hz
  have hrad₁ := radius_neighbor y a haa
  have hrad₂ := radius_neighbor x z hzz
  unfold SameParity at hp
  apply hf
  · unfold SameParity; omega
  · omega

theorem evolve_odd_mono {b : ℕ} (hb : 0<b) {f : State b → ℝ}
    (ho : OddF f) (hm : ParMono f) (n : ℕ) :
    OddF (evolve f n) ∧ ParMono (evolve f n) := by
  induction n with
  | zero => exact ⟨ho,hm⟩
  | succ n ih => exact ⟨step_odd hb ih.1,step_parMono hb ih.2⟩

noncomputable def unitDensity {b : ℕ} (x : State b) : ℝ :=
  if x=centre b then 1/massWeight x else 0

theorem density_even {b : ℕ} : EvenF (@unitDensity b) := by
  intro x
  have hcen : reflect (centre b)=centre b := by
    apply Fin.ext
    simp only [reflect,centre]
    omega
  have hh : reflect x=centre b ↔ x=centre b := by
    constructor
    · intro he
      have h := congrArg reflect he
      rwa [reflect_invol,hcen] at h
    · rintro rfl; exact hcen
  simp only [unitDensity,hh,reflect_weight]

theorem radius_zero_iff {b : ℕ} (x : State b) : radius x=0 ↔ x=centre b := by
  simp only [radius,Fin.ext_iff,centre]
  omega

theorem density_radAnti {b : ℕ} : RadAnti (@unitDensity b) := by
  intro x y _ hr
  by_cases hy : y=centre b
  · have hr0 := (radius_zero_iff y).2 hy
    have hx : x=centre b := (radius_zero_iff x).1 (by omega)
    rw [hx,hy]
  · rw [unitDensity,if_neg hy]
    unfold unitDensity
    split
    · exact one_div_nonneg.mpr (weight_pos _).le
    · exact le_rfl

theorem evolve_density {b : ℕ} (hb : 0<b) (n : ℕ) :
    EvenF (evolve (@unitDensity b) n) ∧ RadAnti (evolve (@unitDensity b) n) := by
  induction n with
  | zero => exact ⟨density_even,density_radAnti⟩
  | succ n ih => exact ⟨step_even hb ih.1,step_radAnti hb ih.1 ih.2⟩

theorem evolve_density_nonneg {b : ℕ} (n : ℕ) (x : State b) :
    0≤evolve (@unitDensity b) n x := by
  induction n generalizing x with
  | zero =>
    unfold evolve unitDensity
    split
    · exact one_div_nonneg.mpr (weight_pos _).le
    · exact le_rfl
  | succ n ih => exact le_step_of_support fun z _ => ih z

#print axioms evolve_density

noncomputable def pair {b : ℕ} (f g : State b → ℝ) : ℝ :=
  ∑ x, massWeight x*f x*g x

theorem reversible_pair {b : ℕ} (hb : 0<b) (f g : State b → ℝ) :
    pair f (step g) = pair (step f) g := by
  unfold pair step
  calc
    _ = ∑ x, ∑ y, massWeight x*K x y*(f x*g y) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = ∑ y, ∑ x, massWeight y*K y x*(f x*g y) := by
      rw [Finset.sum_comm]
      simp only [detailed hb]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      simp only [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      ring

theorem antisym_pair {b : ℕ} (hb : 0<b) (f g : State b → ℝ) :
    pair f (signedStep g) = -pair (signedStep f) g := by
  unfold pair signedStep
  calc
    _ = ∑ x, ∑ y, (massWeight x*Kp x y-massWeight x*Km x y)*(f x*g y) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = ∑ y, ∑ x, (massWeight y*Km y x-massWeight y*Kp y x)*(f x*g y) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      rw [detailed_plus hb x y,detailed_minus hb x y]
    _ = _ := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro y _
      simp only [Finset.mul_sum,Finset.sum_mul]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring

theorem init_pair {b : ℕ} (f : State b → ℝ) :
    pair (@unitDensity b) f = f (centre b) := by
  unfold pair unitDensity
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [mul_one_div_cancel (weight_pos (centre b)).ne',one_mul]

theorem evolve_step_comm {b : ℕ} (n : ℕ) (f : State b → ℝ) :
    evolve (step f) n = step (evolve f n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [evolve,ih]

theorem evolve_transpose {b : ℕ} (hb : 0<b) (n : ℕ) (f g : State b → ℝ) :
    pair f (evolve g n) = pair (evolve f n) g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [evolve,evolve,reversible_pair hb,ih,evolve_step_comm]

theorem density_law {b : ℕ} (hb : 0<b) (n : ℕ) (f : State b → ℝ) :
    evolve f n (centre b) = pair (evolve (@unitDensity b) n) f := by
  rw [← evolve_transpose hb,init_pair]

theorem signedStep_even_odd {b : ℕ} (hb : 0<b) {f : State b → ℝ} (he : EvenF f) :
    OddF (signedStep f) := by
  intro x
  rw [signedStep_eq,signedStep_eq,reflect_up hb,← reflect_left,← reflect_right,he,he]
  ring

theorem signedStep_density_nonpos {b : ℕ} (hb : 0<b) {f : State b → ℝ}
    (hf : RadAnti f) (hn : ∀ x, 0≤f x) (x : State b) (hx : b<x.val) :
    signedStep f x ≤ 0 := by
  have hx0 : x.val≠0 := by omega
  rw [signedStep_eq]
  by_cases h2 : x.val=2*b
  · simpa [up,h2,hx0,hb.ne'] using hn (left x)
  have hw : up x=1/2 := by simp [up,h2,hx0]
  rw [hw]
  have hc : f (right x) ≤ f (left x) := by
    apply hf
    · simp only [SameParity,right,left]; omega
    · simp only [radius,right,left]; omega
  linarith

theorem reflect_parity {b : ℕ} (x : State b) : SameParity (reflect x) x := by
  simp only [SameParity,reflect]
  omega

theorem odd_mono_nonneg_right {b : ℕ} {g : State b → ℝ}
    (ho : OddF g) (hm : ParMono g) (x : State b) (hx : b≤x.val) :
    0≤g x := by
  have h := hm (reflect x) x (reflect_parity x) (by simp only [reflect]; omega)
  rw [ho] at h
  linarith

theorem pair_incoming_mono_nonneg {b : ℕ} (hb : 0<b)
    (f g : State b → ℝ) (he : EvenF f) (hr : RadAnti f)
    (hn : ∀ x, 0≤f x) (ho : OddF g) (hm : ParMono g) :
    0≤pair f (signedStep g) := by
  rw [antisym_pair hb]
  unfold pair
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_nonneg
  intro x _
  have hh := signedStep_even_odd hb he
  have hpos (y : State b) (hy : b<y.val) :
      0≤ -(massWeight y*signedStep f y*g y) := by
    rw [show -(massWeight y*signedStep f y*g y) =
      massWeight y*(-signedStep f y)*g y by ring]
    exact mul_nonneg
      (mul_nonneg (weight_pos _).le (neg_nonneg.mpr (signedStep_density_nonpos hb hr hn _ hy)))
      (odd_mono_nonneg_right ho hm _ hy.le)
  rcases lt_trichotomy b x.val with hx | hx | hx
  · exact hpos x hx
  · have hc : reflect x=x := by
      apply Fin.ext
      simp only [reflect]
      omega
    have hz := ho x
    rw [hc] at hz
    have hz' : g x=0 := by linarith
    simp [hz']
  · have hx' : b<(reflect x).val := by simp only [reflect]; omega
    have h := hpos (reflect x) hx'
    rw [reflect_weight,hh,ho] at h
    simpa only [mul_neg,neg_mul,neg_neg] using h

theorem pair_incoming_mono_nonneg_law {b : ℕ} (hb : 0<b) (n : ℕ)
    (g : State b → ℝ) (ho : OddF g) (hm : ParMono g) :
    0≤evolve (signedStep g) n (centre b) := by
  rw [density_law hb]
  exact pair_incoming_mono_nonneg hb _ _ (evolve_density hb n).1
    (evolve_density hb n).2 (evolve_density_nonneg n) ho hm

def signedPos {b : ℕ} (x : State b) : ℝ := (x.val:ℝ)-(b:ℝ)

noncomputable def drift {b : ℕ} (x : State b) : ℝ := 2*up x-1

theorem pos_odd {b : ℕ} : OddF (@signedPos b) := by
  intro x
  have hx : x.val≤2*b := by omega
  simp only [signedPos,reflect,Nat.cast_sub hx,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem pos_mono {b : ℕ} : ParMono (@signedPos b) := by
  intro x y _ h
  unfold signedPos
  exact sub_le_sub_right (by exact_mod_cast h) _

theorem minus_drift_odd {b : ℕ} (hb : 0<b) : OddF (fun x : State b => -drift x) := by
  intro x
  simp only [drift,reflect_up hb]
  ring

theorem up_anti {b : ℕ} (x y : State b) (h : x.val≤y.val) : up y≤up x := by
  unfold up
  split_ifs <;> norm_num <;> omega

theorem minus_drift_mono {b : ℕ} : ParMono (fun x : State b => -drift x) := by
  intro x y _ h
  have hu := up_anti x y h
  change -(2*up x-1)≤ -(2*up y-1)
  linarith

theorem step_neg {b : ℕ} (f : State b → ℝ) :
    step (fun x => -f x) = fun x => -step f x := by
  funext x
  simp only [step_eq]
  ring

theorem signedStep_neg {b : ℕ} (f : State b → ℝ) :
    signedStep (fun x => -f x) = fun x => -signedStep f x := by
  funext x
  simp only [signedStep_eq]
  ring

theorem evolve_neg {b : ℕ} (f : State b → ℝ) (n : ℕ) :
    evolve (fun x => -f x) n = fun x => -evolve f n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [evolve,ih,step_neg]

/-- The product moment of allocation increments at positions i+1
and i+gap+2. The path-law bridge is below. -/
noncomputable def lagMoment (b i gap : ℕ) : ℝ :=
  evolve (signedStep (evolve (@drift b) gap)) i (centre b)

/-- Cross-moment of increment i+1 with terminal imbalance at horizon i+lag+1. -/
noncomputable def terminalMoment (b i lag : ℕ) : ℝ :=
  evolve (signedStep (evolve (@signedPos b) lag)) i (centre b)

theorem lagMoment_nonpos {b : ℕ} (hb : 0<b) (i gap : ℕ) :
    lagMoment b i gap≤0 := by
  have h := evolve_odd_mono hb (minus_drift_odd hb) minus_drift_mono gap
  have hm := pair_incoming_mono_nonneg_law hb i _ h.1 h.2
  simp only [evolve_neg,signedStep_neg] at hm
  exact neg_nonneg.mp hm

theorem terminalMoment_nonneg {b : ℕ} (hb : 0<b) (i lag : ℕ) :
    0≤terminalMoment b i lag := by
  have h := evolve_odd_mono hb pos_odd pos_mono lag
  exact pair_incoming_mono_nonneg_law hb i _ h.1 h.2

#print axioms lagMoment_nonpos
#print axioms terminalMoment_nonneg

def increment {b : ℕ} (x y : State b) : ℝ := signedPos y-signedPos x

theorem Kp_supported {b : ℕ} (hb : 0<b) (x y : State b) (h : Kp x y≠0) :
    y.val=x.val+1 := by
  by_contra! h'
  have hz := kp_flow hb x y
  rw [if_neg h'] at hz
  exact (mul_ne_zero (weight_pos x).ne' h) hz

theorem Km_supported {b : ℕ} (hb : 0<b) (x y : State b) (h : Km x y≠0) :
    x.val=y.val+1 := by
  by_contra! h'
  have hz := km_flow hb x y
  rw [if_neg h'] at hz
  exact (mul_ne_zero (weight_pos x).ne' h) hz

theorem K_increment {b : ℕ} (hb : 0<b) (x y : State b) :
    K x y*increment x y=Kp x y-Km x y := by
  have hp : Kp x y*increment x y=Kp x y := by
    by_cases h : Kp x y=0
    · simp [h]
    have hy := Kp_supported hb x y h
    have he : increment x y=1 := by
      simp only [increment,signedPos,hy,Nat.cast_add,Nat.cast_one]
      ring
    rw [he,mul_one]
  have hm : Km x y*increment x y= -Km x y := by
    by_cases h : Km x y=0
    · simp [h]
    have hy := Km_supported hb x y h
    have he : increment x y= -1 := by
      simp only [increment,signedPos,hy,Nat.cast_add,Nat.cast_one]
      ring
    rw [he,mul_neg, mul_one]
  rw [K,add_mul,hp,hm,sub_eq_add_neg]

/-- Direct finite path expectation of the reflected walk. At every state the
row of K is exactly the conditional assignment law; each recorded increment
is the signed difference of the successive imbalance states. -/
noncomputable def pathExp {b : ℕ} (g : List ℝ → State b → ℝ) :
    ℕ → State b → ℝ
  | 0,x => g [] x
  | n+1,x => ∑ y, K x y*pathExp (fun as d => g (increment x y::as) d) n y

theorem path_const {b : ℕ} (n : ℕ) (x : State b) (c : ℝ) :
    pathExp (fun _ _ => c) n x=c := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [pathExp,ih,← Finset.sum_mul,row_sum,one_mul]

theorem path_terminal {b : ℕ} (n : ℕ) (x : State b) (f : State b → ℝ) :
    pathExp (fun _ y => f y) n x=evolve f n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [pathExp,ih,evolve,step]

theorem path_scale {b : ℕ} (n : ℕ) (x : State b) (c : ℝ)
    (f : List ℝ → State b → ℝ) :
    pathExp (fun as y => c*f as y) n x=c*pathExp f n x := by
  induction n generalizing x f with
  | zero => rfl
  | succ n ih =>
    simp only [pathExp,ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring

theorem path_skip {b : ℕ} (i n : ℕ) (x : State b) (f : List ℝ → State b → ℝ) :
    pathExp (fun as y => f (as.drop i) y) (i+n) x =
      evolve (fun z => pathExp f n z) i x := by
  induction i generalizing x with
  | zero => simp only [Nat.zero_add,evolve,List.drop_zero]
  | succ i ih =>
    rw [Nat.succ_add]
    simp only [pathExp,List.drop_succ_cons,ih,evolve,step]

theorem path_first_mul {b : ℕ} (hb : 0<b) (n : ℕ) (x : State b)
    (f : List ℝ → State b → ℝ) :
    pathExp (fun as y => as.headD 0 * f as.tail y) (n+1) x =
      signedStep (fun z => pathExp f n z) x := by
  simp only [pathExp,List.headD_cons,List.tail_cons,path_scale,signedStep]
  apply Finset.sum_congr rfl
  intro y _
  rw [← mul_assoc,K_increment hb]

theorem path_first {b : ℕ} (hb : 0<b) (n : ℕ) (x : State b) :
    pathExp (fun as _ => as.headD 0) (n+1) x=drift x := by
  have hc := path_first_mul hb n x (fun _ _ => 1)
  simp only [mul_one,path_const,signedStep_eq,drift] at hc ⊢
  rw [hc]
  ring

theorem path_drift {b : ℕ} (hb : 0<b) (i n : ℕ) (x : State b) :
    pathExp (fun as _ => (as.drop i).headD 0) (i+(n+1)) x =
      evolve (@drift b) i x := by
  rw [path_skip i (n+1) x (fun as _ => as.headD 0)]
  have he : (fun z : State b => pathExp (fun as _ => as.headD 0) (n+1) z)
      = @drift b := funext (path_first hb n)
  rw [he]

theorem drift_odd {b : ℕ} (hb : 0<b) : OddF (@drift b) := by
  intro x
  simp only [drift,reflect_up hb]
  ring

theorem evolve_odd {b : ℕ} (hb : 0<b) (f : State b → ℝ) (hf : OddF f) (n : ℕ) :
    OddF (evolve f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact step_odd hb ih

theorem odd_center {b : ℕ} {f : State b → ℝ} (hf : OddF f) : f (centre b)=0 := by
  have hr : reflect (centre b)=centre b := by
    apply Fin.ext
    simp only [reflect,centre]
    omega
  have he := hf (centre b)
  rw [hr] at he
  linarith

theorem path_increment_mean_zero {b : ℕ} (hb : 0<b) (i n : ℕ) :
    pathExp (fun as _ => (as.drop i).headD 0) (i+(n+1)) (centre b)=0 := by
  rw [path_drift hb]
  exact odd_center (evolve_odd hb _ (drift_odd hb) i)

theorem lagMoment_path_full {b : ℕ} (hb : 0<b) (i gap tail : ℕ) :
    pathExp (fun as _ =>
      (as.drop i).headD 0 * ((as.drop i).tail.drop gap).headD 0)
      (i+((gap+(tail+1))+1)) (centre b)=lagMoment b i gap := by
  rw [path_skip i ((gap+(tail+1))+1) (centre b)
    (fun as _ => as.headD 0 * (as.tail.drop gap).headD 0)]
  unfold lagMoment
  congr 2
  funext z
  rw [path_first_mul hb (gap+(tail+1)) z (fun as _ => (as.drop gap).headD 0)]
  have he : (fun y : State b => pathExp (fun as _ => (as.drop gap).headD 0)
      (gap+(tail+1)) y) = evolve (@drift b) gap :=
    funext (path_drift hb gap tail)
  rw [he]

theorem lagMoment_path {b : ℕ} (hb : 0<b) (i gap : ℕ) :
    pathExp (fun as _ =>
      (as.drop i).headD 0 * ((as.drop i).tail.drop gap).headD 0)
      (i+((gap+1)+1)) (centre b)=lagMoment b i gap :=
  lagMoment_path_full hb i gap 0

theorem terminalMoment_path {b : ℕ} (hb : 0<b) (i lag : ℕ) :
    pathExp (fun as y => (as.drop i).headD 0 * signedPos y)
      (i+(lag+1)) (centre b) = terminalMoment b i lag := by
  rw [path_skip i (lag+1) (centre b) (fun as y => as.headD 0 * signedPos y)]
  unfold terminalMoment
  congr 2
  funext z
  rw [show pathExp (fun as y => as.headD 0 * signedPos y) (lag+1) z =
      pathExp (fun as y => as.headD 0 * (fun (_ : List ℝ) d => signedPos d) as.tail y)
        (lag+1) z by rfl, path_first_mul hb lag z (fun (_ : List ℝ) d => signedPos d)]
  have he : (fun y : State b => pathExp (fun _ z => signedPos z) lag y)
      = evolve (@signedPos b) lag := funext (fun y => path_terminal lag y signedPos)
  rw [he]

theorem path_telescoping {b : ℕ} (n : ℕ) (x : State b) (c : ℝ)
    (f : List ℝ → State b → ℝ → ℝ) :
    pathExp (fun as y => f as y (c+as.sum)) n x =
      pathExp (fun as y => f as y (c+signedPos y-signedPos x)) n x := by
  induction n generalizing x c f with
  | zero => simp only [pathExp,List.sum_nil,add_zero,add_sub_cancel_right]
  | succ n ih =>
    simp only [pathExp,List.sum_cons,← add_assoc]
    apply Finset.sum_congr rfl
    intro y _
    congr 1
    rw [ih]
    congr 1
    funext as z
    congr 1
    unfold increment
    ring

/-- Direct finite-path nonpositivity of all distinct assignment cross-moments.
The marginal assignment means are zero by `path_increment_mean_zero`. -/
theorem path_distinct_covariance_nonpos {b : ℕ} (hb : 0<b) (i gap : ℕ) :
    pathExp (fun as _ =>
      (as.drop i).headD 0 * ((as.drop i).tail.drop gap).headD 0)
      (i+((gap+1)+1)) (centre b)≤0 := by
  rw [lagMoment_path hb]
  exact lagMoment_nonpos hb i gap

/-- Direct finite-path nonnegativity of the assignment covariance row sum,
expressed as the product with the sum of all increments. -/
theorem path_covariance_row_nonneg {b : ℕ} (hb : 0<b) (i lag : ℕ) :
    0≤pathExp (fun as _ => (as.drop i).headD 0 * as.sum) (i+(lag+1)) (centre b) := by
  have h := path_telescoping (i+(lag+1)) (centre b) 0
    (fun as _ r => (as.drop i).headD 0*r)
  have hc : signedPos (centre b)=0 := by simp [signedPos,centre]
  simp only [zero_add,hc,sub_zero] at h
  rw [h,terminalMoment_path hb]
  exact terminalMoment_nonneg hb i lag

theorem K_increment_sq {b : ℕ} (hb : 0<b) (x y : State b) :
    K x y*(increment x y)^2=K x y := by
  by_cases h : K x y=0
  · simp [h]
  rcases support_neighbor hb x y h with h' | h' <;>
    simp only [increment,signedPos,h',Nat.cast_add,Nat.cast_one] <;> ring

theorem path_first_squared {b : ℕ} (hb : 0<b) (n : ℕ) (x : State b) :
    pathExp (fun as _ => (as.headD 0)^2) (n+1) x=1 := by
  simp only [pathExp,List.headD_cons,path_const,K_increment_sq hb,row_sum]

theorem evolve_const {b : ℕ} (n : ℕ) (c : ℝ) :
    evolve (fun _ : State b => c) n = fun _ => c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [evolve,ih]
    funext x
    rw [step,← Finset.sum_mul,row_sum,one_mul]

theorem path_diagonal_one {b : ℕ} (hb : 0<b) (i n : ℕ) :
    pathExp (fun as _ => ((as.drop i).headD 0)^2) (i+(n+1)) (centre b)=1 := by
  rw [path_skip i (n+1) (centre b) (fun as _ => (as.headD 0)^2)]
  have h : (fun x : State b => pathExp (fun as _ => (as.headD 0)^2) (n+1) x)
      = fun _ => 1 := funext (path_first_squared hb n)
  rw [h,evolve_const]

theorem path_distinct_covariance_nonpos_full {b : ℕ} (hb : 0<b) (i gap tail : ℕ) :
    pathExp (fun as _ =>
      (as.drop i).headD 0 * ((as.drop i).tail.drop gap).headD 0)
      (i+((gap+(tail+1))+1)) (centre b)≤0 := by
  rw [lagMoment_path_full hb]
  exact lagMoment_nonpos hb i gap

#print axioms path_distinct_covariance_nonpos
#print axioms path_covariance_row_nonneg
#print axioms path_increment_mean_zero
#print axioms path_diagonal_one
#print axioms path_distinct_covariance_nonpos_full

def allocation (as : List ℝ) (i : ℕ) : ℝ := (as.drop i).headD 0

/-- The matrix entries are expectations under the path law. Individual
means are zero, so these are precisely the covariances. -/
noncomputable def covariance (b n : ℕ) (i j : Fin n) : ℝ :=
  pathExp (fun as _ => allocation as i.val*allocation as j.val) n (centre b)

theorem covariance_symm (b n : ℕ) (i j : Fin n) :
    covariance b n i j=covariance b n j i := by
  unfold covariance
  congr 1
  funext as y
  exact mul_comm _ _

theorem allocation_mean_zero {b n : ℕ} (hb : 0<b) (i : Fin n) :
    pathExp (fun as _ => allocation as i.val) n (centre b)=0 := by
  have he : n=i.val+((n-1-i.val)+1) := by omega
  exact (congrArg (fun k => pathExp (fun as _ => allocation as i.val) k (centre b)) he).trans
    (path_increment_mean_zero hb i.val _ )

theorem covariance_diag_one {b n : ℕ} (hb : 0<b) (i : Fin n) :
    covariance b n i i=1 := by
  unfold covariance allocation
  simp only [← pow_two]
  have he : n=i.val+((n-1-i.val)+1) := by omega
  exact (congrArg (fun k => pathExp (fun as _ => ((as.drop i.val).headD 0)^2) k (centre b)) he).trans
    (path_diagonal_one hb i.val _)

theorem covariance_offdiag_nonpos {b n : ℕ} (hb : 0<b) (i j : Fin n) (hne : i≠j) :
    covariance b n i j≤0 := by
  suffices hm : ∀ i j : Fin n, i.val<j.val → covariance b n i j≤0 by
    rcases lt_or_gt_of_ne (mt Fin.ext hne) with h | h
    · exact hm i j h
    · rw [covariance_symm]
      exact hm j i h
  intro i j h
  let gap := j.val-i.val-1
  let tail := n-j.val-1
  have hn : n=i.val+((gap+(tail+1))+1) := by dsimp [gap,tail]; omega
  have hj : i.val+1+gap=j.val := by dsimp [gap]; omega
  have hm := path_distinct_covariance_nonpos_full hb i.val gap tail
  simp only [← List.drop_one,List.drop_drop,hj,← hn] at hm
  exact hm

theorem path_sum_fin {b : ℕ} {ι : Type*} [Fintype ι]
    (n : ℕ) (x : State b) (f : ι → List ℝ → State b → ℝ) :
    pathExp (fun as y => ∑ j, f j as y) n x = ∑ j, pathExp (f j) n x := by
  induction n generalizing x f with
  | zero => rfl
  | succ n ih =>
    simp only [pathExp,ih,Finset.mul_sum]
    rw [Finset.sum_comm]

theorem path_uses_length {b : ℕ} (n : ℕ) (x : State b)
    (f : List ℝ → State b → ℕ → ℝ) :
    pathExp (fun as y => f as y as.length) n x = pathExp (fun as y => f as y n) n x := by
  induction n generalizing x f with
  | zero => rfl
  | succ n ih =>
    simp only [pathExp,List.length_cons]
    apply Finset.sum_congr rfl
    intro y _
    congr 1
    exact ih y (fun as z q => f (increment x y::as) z (q+1))

theorem sum_allocations (as : List ℝ) :
    (∑ j ∈ Finset.range as.length, allocation as j)=as.sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.length_cons,Finset.sum_range_succ',allocation,List.drop_succ_cons,
      List.drop_zero,List.headD_cons,List.sum_cons]
    unfold allocation at ih
    rw [ih,add_comm]

theorem covariance_row_sum_nonneg {b n : ℕ} (hb : 0<b) (i : Fin n) :
    0≤∑ j, covariance b n i j := by
  unfold covariance
  rw [← path_sum_fin n (centre b) (fun (j : Fin n) as _ => allocation as i.val * allocation as j.val)]
  simp only [← Finset.mul_sum,Fin.sum_univ_eq_sum_range]
  rw [← path_uses_length n (centre b) (fun as _ q =>
    allocation as i.val*(∑ j ∈ Finset.range q, allocation as j)),]
  simp only [sum_allocations]
  have hn : n=i.val+((n-i.val-1)+1) := by omega
  exact (path_covariance_row_nonneg hb i.val _).trans_eq
    (congrArg (fun k => pathExp (fun as _ => allocation as i.val*as.sum) k (centre b)) hn).symm

def weightedTotal {n : ℕ} (w : Fin n → ℝ) (as : List ℝ) : ℝ :=
  ∑ i, w i*allocation as i.val

theorem weighted_total_mean_zero {b n : ℕ} (hb : 0<b) (w : Fin n → ℝ) :
    pathExp (fun as _ => weightedTotal w as) n (centre b)=0 := by
  unfold weightedTotal
  rw [path_sum_fin n (centre b) (fun i as _ => w i*allocation as i.val)]
  simp only [path_scale,allocation_mean_zero hb,mul_zero,Finset.sum_const_zero]

theorem weighted_total_second (b n : ℕ) (w : Fin n → ℝ) :
    pathExp (fun as _ => (weightedTotal w as)^2) n (centre b) =
      ∑ i, ∑ j, w i*w j*covariance b n i j := by
  have hf : (fun as (_ : State b) => (weightedTotal w as)^2) =
      (fun as _ => ∑ i, ∑ j, (w i*w j)*(allocation as i.val*allocation as j.val)) := by
    funext as y
    rw [pow_two, weightedTotal, Fintype.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hf, path_sum_fin n (centre b)]
  simp only [path_sum_fin, path_scale, covariance]

theorem terminal_balance_mean_zero {b : ℕ} (hb : 0<b) (n : ℕ) :
    pathExp (fun _ y => signedPos y) n (centre b)=0 := by
  rw [path_terminal]
  exact odd_center (evolve_odd hb _ pos_odd n)

theorem terminal_balance_second (b n : ℕ) :
    pathExp (fun _ y => (signedPos y)^2) n (centre b)=
      ∑ i, ∑ j, covariance b n i j := by
  have hq := weighted_total_second b n (fun _ : Fin n => 1)
  simp only [weightedTotal,one_mul,Fin.sum_univ_eq_sum_range] at hq
  rw [← path_uses_length n (centre b) (fun as _ q =>
    (∑ j ∈ Finset.range q, allocation as j)^2)] at hq
  simp only [sum_allocations] at hq
  have hs := path_telescoping n (centre b) 0 (fun _ _ t => t^2)
  have hc : signedPos (centre b)=0 := by simp [signedPos,centre]
  simp only [zero_add,hc,sub_zero] at hs
  rw [hs] at hq
  exact hq

#print axioms covariance_offdiag_nonpos
#print axioms covariance_diag_one
#print axioms covariance_row_sum_nonneg
#print axioms weighted_total_mean_zero
#print axioms weighted_total_second
#print axioms terminal_balance_second
end BigStickAllWidths
