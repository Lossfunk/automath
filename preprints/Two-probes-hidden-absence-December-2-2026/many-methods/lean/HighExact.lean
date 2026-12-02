import HighUpper
import HighWitness

namespace HiddenAtom.Many.High
open scoped BigOperators
noncomputable section

variable {I J : Type*} [DecidableEq I] [Fintype I] [Fintype J]

theorem squares_mean (m n : J→ℝ) (r : J→I→ℝ) (h : sameMoments m n r) :
    expectation m (fun j => squares (r j)) = expectation n (fun j => squares (r j)) := by
  have e (w : J→ℝ) :
      expectation w (fun j => squares (r j)) =
        ∑ i : I, expectation w (fun j => r j i*r j i) := by
    unfold expectation squares
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [e m,e n]
  exact Finset.sum_congr rfl (fun i _ => h.2 i i)

theorem expectation_affine (m : J→ℝ) (f g : J→ℝ) (a b : ℝ) :
    expectation m (fun j => a*f j+b*g j)=a*expectation m f+b*expectation m g := by
  unfold expectation
  conv_lhs => enter [2,j]; rw [mul_add,show m j*(a*f j)=a*(m j*f j) by ring,
    show m j*(b*g j)=b*(m j*g j) by ring]
  rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]

theorem high_upper (H : ℕ) (K e x : ℝ) (hh : 1≤(H:ℝ))
    (hK : K=2*(H:ℝ)) (hc : K=count (I:=I)) (he : 0<e) (he1 : e≤1)
    (hx0 : 0≤x) (hx : x≤e/2) (hr : poly H e x=0)
    (m n : J→ℝ) (r : J→I→ℝ) (hm : prob m) (hn : prob n)
    (hd : ∀ j, domain e (r j)) (same : sameLaw m n r) :
    |expectation m (fun j => absent (r j))-expectation n (fun j => absent (r j))|
      ≤ width K e ((H:ℝ)+x) := by
  let l := slope K e x
  let s := (H:ℝ)+x
  let B := gap K e s
  let D := norm K e s
  have hK2 : 2≤K := by linarith
  have hke : e<K := by linarith
  have hs₁ : e≤s := by unfold s; linarith
  have hs₂ : s≤K := by unfold s; linarith
  have B0 : 0≤B := mul_nonneg (sub_nonneg.mpr hs₁) (sub_nonneg.mpr hs₂)
  have Dp : 0<D := add_pos_of_pos_of_nonneg (mul_pos he (by linarith)) B0
  have lbd : 0≤l ∧ l≤1 := by simpa [l,hK] using slope_bounds H e x hh he he1 hx0 hx hr
  let S : J→ℝ := fun j => subtotal (r j)
  let Q : J→ℝ := fun j => squares (r j)
  let g : J→ℝ := fun j => (score K e l (S j) (Q j)+B/2)/D
  have mom := (law_iff m n r hm hn).mp same
  have gm : expectation m g=expectation n g := by
    let f : J→ℝ := fun j => ccoef K e l*(S j)^2+acoef K e l*S j+(e*K+B/2)
    have eq : g = fun j => (1/D)*f j + (-l/D)*Q j := by
      funext j
      dsimp [g,f]
      rw [score_expand K e l _ _ (sub_pos.mpr hke).ne']
      field_simp [Dp.ne']
      <;> ring
    rw [eq,expectation_affine,expectation_affine,squares_mean m n r mom]
    have pm := poly_moments m n r hm hn mom (ccoef K e l) (acoef K e l) (e*K+B/2)
    rw [show expectation m f=expectation n f from pm]
  have bb : ∀ j, |absent (r j)-g j|≤B/(2*D) := by
    intro j
    classical
    by_cases hz : ∀ i, r j i=0
    · have hS : S j=0 := by simp [S,subtotal,hz]
      have hQ : Q j=0 := by simp [Q,squares,hz]
      rw [show absent (r j)=1 from if_pos hz]
      have eq : 1-g j=B/(2*D) := by
        dsimp only [g]
        rw [hS,hQ]
        have z : score K e l 0 0=e*K := by simp [score,G]
        rw [z]
        field_simp [Dp.ne']
        dsimp [D,norm,B]
        ring
      rw [eq,abs_of_nonneg (div_nonneg B0 (by positivity))]
    · have hL : -B≤score K e l (S j) (Q j) := by
        simpa [B,s,l,hK,S,Q] using score_ge_neg_gap H e x hh he he1 hx0 hx hr (r j) (hd j)
      have hU : score K e l (S j) (Q j)≤0 :=
        score_le_zero K e l hc hK2 he he1 lbd.1 lbd.2 (r j) (hd j) hz
      rw [show absent (r j)=0 from if_neg hz,abs_le]
      dsimp only [g]
      rw [zero_sub,neg_le_neg_iff]
      simp only [←neg_div]
      constructor
      · rw [show B/(2*D)=(B/2)/D by ring]
        exact div_le_div_of_nonneg_right (by linarith) Dp.le
      · rw [show B/(2*D)=(B/2)/D by ring]
        exact div_le_div_of_nonneg_right (by linarith) Dp.le
  have out := upper_width m n (fun j => absent (r j)) g hm hn bb gm
  convert out using 1
  unfold width
  change B/D=2*(B/(2*D))
  ring

theorem even_high_sharp (h : ℕ) (e x : ℝ) (he : 0<e) (he1 : e≤1)
    (hx0 : 0≤x) (hx : x≤e/2) (hr : poly ((h:ℝ)+1) e x=0) :
    Sharp (EvenMethods h) e (width (evenCount h) e ((h:ℝ)+1+x)) := by
  let H : ℕ := h+1
  let K := evenCount h
  let s := (h:ℝ)+1+x
  have hh : 1≤(H:ℝ) := by
    simp only [H,Nat.cast_add,Nat.cast_one]
    linarith [show 0≤(h:ℝ) from Nat.cast_nonneg h]
  have hK : K=2*(H:ℝ) := by simp [K,evenCount,H,Nat.cast_add]
  have hc : K=count (I:=EvenMethods h) := (card_even h).symm
  have hr' : poly H e x=0 := by simpa [H,Nat.cast_add] using hr
  have hes : e≤s := by dsimp [s]; have hn : 0≤(h:ℝ) := Nat.cast_nonneg h; linarith
  have hsk : s≤K := by dsimp [s,K,evenCount]; have hn : 0≤(h:ℝ) := Nat.cast_nonneg h; linarith
  have hke : e<K := by dsimp [K,evenCount]; linarith [show 0≤(h:ℝ) from Nat.cast_nonneg h]
  constructor
  · intro L _ m n r hm hn hd eq
    simpa [H,Nat.cast_add] using high_upper H K e x hh hK hc he he1 hx0 hx hr' m n r hm hn hd eq
  · have hh' : 1≤(h:ℝ)+1 := by linarith [show 0≤(h:ℝ) from Nat.cast_nonneg h]
    have rootZ := root_sq ((h:ℝ)+1) e x hh' he1 hr
    have Q : squares (packed h x) = G K e s := by
      rw [packed_squares]
      exact rootZ
    exact shifted_attains (Sum.inl (Sum.inl ())) e K s he he1 hc hes hsk hke
      (packed h x) (packed_domain h e x he1 hx0 (by linarith)) (packed_subtotal h x) Q

theorem even_high_exists (h : ℕ) (e : ℝ) (he : 0<e) (he1 : e≤1)
    (hf : evenCount h/(evenCount h+1)≤e) :
    ∃ x ∈ Set.Icc 0 (e/2), poly ((h:ℝ)+1) e x=0 ∧
      Sharp (EvenMethods h) e (width (evenCount h) e ((h:ℝ)+1+x)) := by
  obtain ⟨x,hx,hp⟩ := root_exists ((h:ℝ)+1) e (by linarith [show 0≤(h:ℝ) from Nat.cast_nonneg h])
    he he1 hf
  exact ⟨x,hx,hp,even_high_sharp h e x he he1 hx.1 hx.2 hp⟩

#print axioms high_upper
#print axioms even_high_exists
end
end HiddenAtom.Many.High
