import SeedLevel

noncomputable section
open scoped BigOperators
namespace PairedDiscordance
namespace Seeded

variable {T Y Z : Type}

theorem expect_center (P : OutcomeLaw T) (a : Seeded T ℝ) :
    a.eval P (fun y => y-a.eval P id)=0 := by
  simp only [sub_eq_add_neg,eval_add,eval_const,id]
  change a.eval P id - a.eval P id = 0
  ring

theorem expect_center_sq (P : OutcomeLaw T) (a : Seeded T ℝ) :
    a.eval P (fun y => (y-a.eval P id)^2) ≤ a.eval P (fun y => y^2) := by
  let c := a.eval P id
  have h (y : ℝ) : (y-c)^2=y^2+((-2*c)*y+c^2) := by ring
  change a.eval P (fun y => (y-c)^2) ≤ _
  simp only [h,eval_add,eval_const]
  rw [show (HMul.hMul (-2*c) : ℝ → ℝ) = (fun y => (-2*c)*id y) from rfl, eval_smul]
  change _ + ((-2*c)*c+c^2) ≤ _
  nlinarith

def sums (a : Seeded T ℝ) : ℕ → Seeded T ℝ
  | 0 => pure T 0
  | n+1 => a.zip (sums a n) (·+·)

theorem sums_depth (P : OutcomeLaw T) (a : Seeded T ℝ) (n : ℕ) :
    (a.sums n).depth P=(n:ℝ)*a.depth P := by
  induction n with
  | zero => simp [sums,depth_pure]
  | succ n ih => simp only [sums,depth_zip,ih,Nat.cast_succ]; ring

theorem sums_center_second (P : OutcomeLaw T) (a : Seeded T ℝ) (n : ℕ) :
    (a.sums n).eval P (fun y => (y-(n:ℝ)*a.eval P id)^2) =
    (n:ℝ)*a.eval P (fun y => (y-a.eval P id)^2) := by
  have hzero (n : ℕ) : (a.sums n).eval P (fun y => y-(n:ℝ)*a.eval P id)=0 := by
    induction n with
    | zero => simp [sums,eval_pure]
    | succ n ih =>
      simp only [sums,eval_zip,Nat.cast_succ]
      have h (y z : ℝ) : y+z-((n:ℝ)+1)*a.eval P id =
          (y-a.eval P id)+(z-(n:ℝ)*a.eval P id) := by ring
      simp only [h,eval_add,eval_const,ih,add_zero,expect_center]
  induction n with
  | zero => simp [sums,eval_pure]
  | succ n ih =>
    simp only [sums,eval_zip,Nat.cast_succ]
    let c := a.eval P id
    have h (y z : ℝ) : (y+z-((n:ℝ)+1)*c)^2 =
      (y-c)^2 + ((2*(y-c))*(z-(n:ℝ)*c) + (z-(n:ℝ)*c)^2) := by ring
    change a.eval P (fun y => (a.sums n).eval P (fun z => (y+z-((n:ℝ)+1)*c)^2)) = _
    have hz : (a.sums n).eval P (fun y => y-(n:ℝ)*c)=0 := hzero n
    have hv : (a.sums n).eval P (fun y => (y-(n:ℝ)*c)^2) =
        (n:ℝ)*a.eval P (fun y => (y-c)^2) := ih
    simp only [h,eval_add,eval_const,eval_smul,hz,mul_zero,zero_add,hv]
    change a.eval P (fun y => (y-c)^2) + (n:ℝ)*a.eval P (fun y => (y-c)^2) = _
    ring

theorem sums_bad_le (P : OutcomeLaw T) (a : Seeded T ℝ) (n : ℕ) (hn : 0 < n)
    (s : ℝ) (hs : 0 < s) :
    (a.sums n).eval P (ind (fun y => ¬ |y/(n:ℝ)-a.eval P id| ≤ s)) ≤
      a.eval P (fun y => y^2)/((n:ℝ)*s^2) := by
  classical
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let c := a.eval P id
  let d := ((n:ℝ)*s)^2
  have hd : 0 < d := by dsimp [d]; positivity
  calc
    _ ≤ (a.sums n).eval P (fun y => d⁻¹*(y-(n:ℝ)*c)^2) := by
      apply eval_mono
      intro y
      change ind (fun y => ¬ |y/(n:ℝ)-c| ≤ s) y ≤ _
      by_cases h : |y/(n:ℝ)-c| ≤ s
      · simp only [ind,not_not,h,if_false]
        positivity
      · simp only [ind,if_pos h]
        rw [mul_comm,← div_eq_mul_inv,le_div_iff₀ hd,one_mul]
        have H : (n:ℝ)*s ≤ |y-(n:ℝ)*c| := by
          have he : |y-(n:ℝ)*c| = |y/(n:ℝ)-c| *(n:ℝ) := by
            conv_rhs => rw [← abs_of_pos hn', ← abs_mul]
            congr 1
            field_simp [hn'.ne']
          rw [he,mul_comm (n:ℝ) s]
          exact mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge h)) hn'.le
        dsimp [d]
        have hs' : 0 ≤ (n:ℝ)*s := (mul_pos hn' hs).le
        simpa only [sq_abs] using pow_le_pow_left₀ hs' H 2
    _ = d⁻¹*((n:ℝ)*a.eval P (fun y => (y-c)^2)) := by
      rw [eval_smul,sums_center_second]
    _ ≤ d⁻¹*((n:ℝ)*a.eval P (fun y => y^2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (expect_center_sq P a) hn'.le) (inv_nonneg.mpr hd.le)
    _ = _ := by
      dsimp [d]
      field_simp [hn'.ne',hs.ne']
      ring

theorem capped_bind (t : PairTree T Y) (k : Y → PairTree T Z) (m n : ℕ)
    (ht : t.Capped m) (hk : ∀ y, (k y).Capped n) : (t.bind k).Capped (m+n) := by
  have mono (t : PairTree T Z) (a b : ℕ) (h : a ≤ b) (ht : t.Capped a) : t.Capped b := by
    induction t generalizing a b with
    | stop y => trivial
    | sample i t ih =>
      obtain ⟨ha,ht⟩ := ht
      exact ⟨lt_of_lt_of_le ha h, fun o => ih o (a-1) (b-1) (Nat.sub_le_sub_right h 1) (ht o)⟩
  induction t generalizing m with
  | stop y => exact mono _ n (m+n) (Nat.le_add_left _ _) (hk y)
  | sample i t ih =>
    obtain ⟨hm,ht⟩ := ht
    refine ⟨by omega, fun o => ?_⟩
    rw [show m+n-1=m-1+n by omega]
    exact ih o _ (ht o)

theorem capped_map {W : Type} (a : Seeded T Y) (f : Y → W) (m : ℕ) (ha : a.capped m) :
    (a.map f).capped m := by
  intro s
  simpa only [Nat.add_zero] using capped_bind (a.tree s) (fun y => .stop (f y)) m 0 (ha s) (fun _ => trivial)

theorem capped_zip {W : Type} (a : Seeded T Y) (b : Seeded T Z) (f : Y → Z → W)
    (m n : ℕ) (ha : a.capped m) (hb : b.capped n) : (a.zip b f).capped (m+n) := by
  intro s
  exact capped_bind _ _ m n (ha s.1) (fun y => capped_map b (f y) n hb s.2)

end Seeded
end PairedDiscordance
