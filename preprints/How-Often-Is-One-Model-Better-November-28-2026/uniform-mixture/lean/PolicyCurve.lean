import PolicyGrid

noncomputable section
open scoped BigOperators
namespace UniformPolicy
open PairedDiscordance

theorem ramp_first (x : ℝ) (h0 : 0≤x) (h1 : x≤1/2) : ramp x = 2*x^2 := by
  unfold ramp posSquare
  rw [max_eq_left h0,max_eq_right (by linarith : x-1/2≤0),
    max_eq_right (by linarith : x-1≤0)]
  ring

theorem ramp_second (x : ℝ) (h0 : 1/2≤x) (h1 : x≤1) : ramp x = 1-2*(1-x)^2 := by
  unfold ramp posSquare
  rw [max_eq_left (by linarith : 0≤x),max_eq_left (by linarith : 0≤x-1/2),
    max_eq_right (by linarith : x-1≤0)]
  ring

theorem ramp_mono : Monotone ramp := by
  intro x y hxy
  by_cases hx : x≤0
  · rw [ramp_low _ hx]; exact (ramp_unit _).1
  by_cases hy : 1≤y
  · rw [ramp_high _ hy]; exact (ramp_unit _).2
  have x0 : 0≤x := (lt_of_not_ge hx).le
  have y1 : y≤1 := (lt_of_not_ge hy).le
  have hsmall (u v : ℝ) (hu : 0≤u) (hv : v≤1/2) (huv : u≤v) : ramp u≤ramp v := by
    rw [ramp_first u hu (huv.trans hv),ramp_first v (hu.trans huv) hv]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huv 2) (by norm_num)
  have hlarge (u v : ℝ) (hu : 1/2≤u) (hv : v≤1) (huv : u≤v) : ramp u≤ramp v := by
    rw [ramp_second u hu (huv.trans hv),ramp_second v (hu.trans huv) hv]
    have hf := pow_le_pow_left₀ (sub_nonneg.mpr hv) (sub_le_sub_left huv 1) 2
    linarith only [hf]
  rcases le_total y (1/2) with hs | hs
  · exact hsmall x y x0 hs hxy
  rcases le_total (1/2) x with hb | hb
  · exact hlarge x y hb y1 hxy
  exact (hsmall x (1/2) x0 le_rfl hb).trans (hlarge (1/2) y le_rfl y1 hs)

theorem base_grid_variation {M : ℕ} (g : Fin (M+1)→ℝ) (hmon : Monotone g)
    (origin Δ x₀ x₁ : ℝ) (hd : 0 < Δ) :
    totalVariation (gridIncrements (fun j => smoothed origin Δ (mix (g j) x₀ x₁))) ≤ 2 := by
  let f := fun t => smoothed origin Δ (mix t x₀ x₁)
  have hunit (t : ℝ) : 0≤f t ∧ f t≤1 := ramp_unit _
  let a := g 0
  let b := g (Fin.last M)
  have hg (j : Fin (M+1)) : a≤g j ∧ g j≤b := ⟨hmon (Fin.zero_le j),hmon (Fin.le_last j)⟩
  have hab : a≤b := (hg (Fin.last M)).1
  have hpath : InPath a b (List.ofFn g) := by
    refine ⟨?_,List.pairwise_ofFn.mpr (fun i j hlt => hmon hlt.le)⟩
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact hg j
  have h := grid_variation_travel f g a b hmon hg
  rw [abs_of_nonneg (hunit a).1] at h
  have e (x y : ℝ) : mix y x₀ x₁-mix x x₀ x₁ = (y-x)*(x₁-x₀) := by unfold mix; ring
  rcases le_total x₀ x₁ with hm | hm
  · have hf (x y : ℝ) (_ : a≤x) (hxy : x≤y) (_ : y≤b) : f x≤f y := by
      apply ramp_mono
      apply div_le_div_of_nonneg_right _ hd.le
      apply sub_le_sub_right
      exact sub_nonneg.mp ((e x y).symm ▸ mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hm))
    rw [travel_mono f a b _ hab hpath hf] at h
    exact h.trans (by linarith only [(hunit b).2])
  · have hf (x y : ℝ) (_ : a≤x) (hxy : x≤y) (_ : y≤b) : f y≤f x := by
      apply ramp_mono
      apply div_le_div_of_nonneg_right _ hd.le
      apply sub_le_sub_right
      exact sub_nonpos.mp ((e x y).symm ▸ mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy) (sub_nonpos.mpr hm))
    have he := travel_mono (fun x => -f x) a b _ hab hpath
      (fun x y hx hxy hy => neg_le_neg (hf x y hx hxy hy))
    rw [travel_neg] at he
    change travel f a (List.ofFn g) b = -f b - -f a at he
    rw [he] at h
    exact h.trans (by linarith only [(hunit a).2,(hunit b).1])

theorem curve_grid_tail {A : Type*} [Fintype A] {n M : ℕ}
    (p : Fin n → A → ℝ) (hp : ∀ i a,0≤p i a) (hn : ∀ i,(∑ a,p i a)=1)
    (Y : Fin n → A → Fin (M+1) → ℝ) (u : ℝ) (hu : 0<u) :
    (∑ w,productMass p w *
      (if ∃ j, u < |(∑ i,Y i (w i) j) - ∑ v,productMass p v*(∑ i,Y i (v i) j)|
        then 1 else 0)) ≤
      (16 * ∑ i,∑ a,p i a*(totalVariation (gridIncrements (Y i a)))^2)/(u^2) := by
  let F : (Fin n→A) → ℕ → ℝ := fun w t => incrementsCurve (fun i => gridIncrements (Y i (w i))) t
  have he (w : Fin n→A) (j : Fin (M+1)) : F w j.val = ∑ i,Y i (w i) j := by
    simp only [F,incrementsCurve,grid_prefix]
  apply le_trans _ (functional_mean_tail p hp hn (fun i a => gridIncrements (Y i a)) u hu)
  apply Finset.sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_left _ (productMass_nonneg p hp w)
  split
  · rename_i hj
    obtain ⟨j,hj⟩ := hj
    have hpoint : u < |F w j.val - meanCurve (productMass p) F j.val| := by simpa [he,meanCurve] using hj
    have hsv := mul_pos (sub_pos.mpr hpoint) (add_pos_of_nonneg_of_pos (abs_nonneg (F w j.val - meanCurve (productMass p) F j.val)) hu)
    have hs : u^2 < (F w j.val - meanCurve (productMass p) F j.val)^2 := by
      rw [← sq_abs (F w j.val - meanCurve (productMass p) F j.val)]
      nlinarith only [hsv]
    have hmax : u^2 < maxSquared M (fun t => F w t - meanCurve (productMass p) F t) :=
      hs.trans_le (Finset.le_sup' (fun t => (F w t - meanCurve (productMass p) F t)^2) (Finset.mem_range.mpr j.isLt))
    simp [F] at hmax
    simp [hmax]
  · split <;> norm_num

end UniformPolicy
#print axioms UniformPolicy.base_grid_variation
#print axioms UniformPolicy.curve_grid_tail
