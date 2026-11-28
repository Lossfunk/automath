import Amplify


noncomputable section
open scoped BigOperators
namespace PairedDiscordance
set_option linter.unusedSectionVars false

variable {T : Type} [Fintype T] [Nonempty T]

def capMean (a : Seeded T ℝ) (N B : ℕ) : Seeded T ℝ :=
  ((a.sums N).cut B).map (fun x => x.elim 0 (fun y => y/(N:ℝ)))

theorem capMean_capped (a : Seeded T ℝ) (N B : ℕ) :
    (capMean a N B).capped B :=
  Seeded.capped_map _ _ _ (Seeded.capped_cut _ _)

theorem capMean_fail (P : OutcomeLaw T) (a : Seeded T ℝ)
    (N B : ℕ) (hN : 0 < N) (hB : 0 < B) (s : ℝ) (hs : 0 < s) :
    (capMean a N B).eval P (ind (fun y => ¬ |y-a.eval P id| ≤ s)) ≤
      a.eval P (fun y => y^2)/((N:ℝ)*s^2) + (N:ℝ)*a.depth P/(B:ℝ) := by
  unfold capMean
  rw [Seeded.eval_map]
  let g (y : ℝ) := |y/(N:ℝ)-a.eval P id| ≤ s
  have h := Seeded.cut_bad_le P (a.sums N) B hB g
  rw [Seeded.sums_depth] at h
  apply le_trans _ (h.trans (add_le_add_right (Seeded.sums_bad_le P a N hN s hs) _))
  apply Seeded.eval_mono
  intro x
  cases x with
  | some y => rfl
  | none => simp only [ind,Option.elim,not_false_eq_true,if_true]; split <;> norm_num

def estimate (origin Δ : ℝ) (m J N B k : ℕ) : Seeded T ℝ :=
  ((capMean (panelLevel origin Δ m J) N B).copies k).map median

theorem estimate_capped (origin Δ : ℝ) (m J N B k : ℕ) :
    (estimate (T:=T) origin Δ m J N B k).capped (k*B) :=
  Seeded.capped_map _ _ _ (Seeded.copies_capped _ _ _ (capMean_capped _ _ _))

theorem estimate_fail (P : OutcomeLaw T) (origin Δ ε q : ℝ)
    (m J N B k : ℕ) (hm : 0 < m) (hN : 0 < N) (hB : 0 < B) (hk : 0 < k)
    (hd : 0 < Δ) (he : 0 < ε) (hscale : 1 ≤ (m:ℝ)*Δ)
    (hvariance : 295936 ≤ (N:ℝ)*ε^2)
    (hcost : 8*(N:ℝ)*(3*(m:ℝ)+2*(m:ℝ)^2*q) ≤ (B:ℝ))
    (hbias : 4/(2:ℝ)^J ≤ ε/8) (hq : panelMean (discordance P) ≤ q) :
    (estimate (T:=T) origin Δ m J N B k).eval P
      (ind (fun y => ¬ |y-panelMean (fun i => smoothed origin Δ (pairedMean P i))| ≤ ε/4)) ≤ (7/8:ℝ)^k := by
  let a := panelLevel (T:=T) origin Δ m J
  let c := panelMean (fun i => smoothed origin Δ (pairedMean P i))
  have hs : 0 < ε/8 := by positivity
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hB' : (0:ℝ) < B := by exact_mod_cast hB
  have h₂ : a.eval P (fun y => y^2)/((N:ℝ)*(ε/8)^2) ≤ 1/8 := by
    rw [div_le_iff₀ (by positivity)]
    have h := panelLevel_second P origin Δ hd m J hm hscale
    change a.eval P (fun y => y^2) ≤ 578 at h
    nlinarith only [h,hvariance]
  have hC : (N:ℝ)*a.depth P/(B:ℝ) ≤ 1/8 := by
    rw [div_le_iff₀ hB']
    have h := mul_le_mul_of_nonneg_left (panelLevel_cost P origin Δ m J q hq) hn.le
    change (N:ℝ)*a.depth P ≤ _ at h
    linarith only [h,hcost]
  have hBlock : (capMean a N B).eval P (ind (fun y => ¬ |y-a.eval P id| ≤ ε/8)) ≤ 1/4 := by
    linarith only [capMean_fail P a N B hN hB (ε/8) hs,h₂,hC]
  have hb : |a.eval P id-c| ≤ ε/8 :=
    (panelLevel_bias P origin Δ hd m J hm hscale).trans hbias
  refine le_trans ?_ (Seeded.median_failure P (capMean a N B) k hk (a.eval P id) (ε/8) hBlock)
  apply Seeded.eval_mono
  intro y
  classical
  by_cases hy : |y-a.eval P id| ≤ ε/8
  · have H := (abs_sub_le y (a.eval P id) c).trans (add_le_add hy hb)
    have hc : |y-c| ≤ ε/4 := by linarith
    change ind (fun y => ¬ |y-c| ≤ ε/4) y ≤ _
    simp [ind,hy,hc]
  · simp only [ind,hy,not_false_eq_true,if_true]; split <;> norm_num

def makeCI (ε l u : ℝ) : ℝ × ℝ :=
  if l-ε/4 ≤ u+ε/4 then (l-ε/4,u+ε/4) else (0,1)

def panelCI (τ Δ ε : ℝ) (m J N B k : ℕ) : Seeded T (ℝ × ℝ) :=
  (estimate τ Δ m J N B k).zip (estimate (τ-Δ) Δ m J N B k) (makeCI ε)

def panelTarget (P : OutcomeLaw T) (τ : ℝ) : ℝ :=
  panelMean (ind (fun i => τ<pairedMean P i))

def panelBand (P : OutcomeLaw T) (τ Δ : ℝ) : ℝ :=
  panelMean (ind (fun i => |pairedMean P i-τ|≤Δ))

theorem panel_bracket (P : OutcomeLaw T) (τ Δ : ℝ) (hd : 0 < Δ) :
    let L := panelMean (fun i => smoothed τ Δ (pairedMean P i))
    let U := panelMean (fun i => smoothed (τ-Δ) Δ (pairedMean P i))
    L ≤ panelTarget P τ ∧ panelTarget P τ ≤ U ∧ U-L ≤ panelBand P τ Δ := by
  classical
  dsimp [panelTarget,panelBand]
  refine ⟨panelMean_mono _ _ (fun i => (envelopes τ Δ _ hd).1),
    panelMean_mono _ _ (fun i => (envelopes τ Δ _ hd).2.1),?_⟩
  have h := panelMean_mono (fun i => smoothed (τ-Δ) Δ (pairedMean P i) +
      (-1:ℝ)*smoothed τ Δ (pairedMean P i))
    (ind (fun i => |pairedMean P i-τ|≤Δ)) (fun i => by
      have hh := (envelopes τ Δ (pairedMean P i) hd).2.2.2
      change smoothed (τ-Δ) Δ (pairedMean P i) + (-1:ℝ)*smoothed τ Δ (pairedMean P i) ≤
        if |pairedMean P i-τ|≤Δ then (1:ℝ) else 0
      dsimp [above,below] at hh
      linarith)
  rw [panelMean_add,panelMean_smul] at h
  linarith

theorem panelCI_capped (τ Δ ε : ℝ) (m J N B k : ℕ) :
    (panelCI (T:=T) τ Δ ε m J N B k).capped (2*k*B) := by
  unfold panelCI
  rw [show 2*k*B=k*B+k*B by ring]
  exact Seeded.capped_zip _ _ _ _ _ (estimate_capped _ _ _ _ _ _ _) (estimate_capped _ _ _ _ _ _ _)

theorem finite_panel_comparison_upper (P : OutcomeLaw T) (τ Δ ε q : ℝ)
    (m J N B k : ℕ) (hm : 0 < m) (hN : 0 < N) (hB : 0 < B) (hk : 0 < k)
    (hd : 0 < Δ) (he : 0 < ε) (hscale : 1 ≤ (m:ℝ)*Δ)
    (hvariance : 295936 ≤ (N:ℝ)*ε^2)
    (hcost : 8*(N:ℝ)*(3*(m:ℝ)+2*(m:ℝ)^2*q) ≤ (B:ℝ))
    (hbias : 4/(2:ℝ)^J ≤ ε/8) (hq : panelMean (discordance P) ≤ q) :
    (panelCI (T:=T) τ Δ ε m J N B k).capped (2*k*B) ∧
    (panelCI (T:=T) τ Δ ε m J N B k).eval P (ind (fun I =>
      ¬ (I.1 ≤ panelTarget P τ ∧ panelTarget P τ ≤ I.2 ∧
        I.2-I.1 ≤ panelBand P τ Δ+ε))) ≤ 2*(7/8:ℝ)^k := by
  classical
  refine ⟨panelCI_capped _ _ _ _ _ _ _ _,?_⟩
  let L := panelMean (fun i => smoothed τ Δ (pairedMean P i))
  let U := panelMean (fun i => smoothed (τ-Δ) Δ (pairedMean P i))
  let a := estimate (T:=T) τ Δ m J N B k
  let b := estimate (T:=T) (τ-Δ) Δ m J N B k
  let eL := ind (fun y : ℝ => ¬ |y-L| ≤ ε/4)
  let eU := ind (fun y : ℝ => ¬ |y-U| ≤ ε/4)
  let e := ind (fun I : ℝ × ℝ => ¬ (I.1 ≤ panelTarget P τ ∧ panelTarget P τ ≤ I.2 ∧
        I.2-I.1 ≤ panelBand P τ Δ+ε))
  have hbr : L ≤ panelTarget P τ ∧ panelTarget P τ ≤ U ∧ U-L ≤ panelBand P τ Δ :=
    panel_bracket P τ Δ hd
  have H (l u : ℝ) : e (makeCI ε l u) ≤ eL l+eU u := by
    by_cases hl : |l-L| ≤ ε/4 <;> by_cases hu : |u-U| ≤ ε/4
    · have hll := abs_le.mp hl
      have huu := abs_le.mp hu
      have ht : l-ε/4 ≤ u+ε/4 := by linarith [hbr.1,hbr.2.1]
      have heq : (makeCI ε l u).1 ≤ panelTarget P τ ∧
          panelTarget P τ ≤ (makeCI ε l u).2 ∧
          (makeCI ε l u).2-(makeCI ε l u).1 ≤ panelBand P τ Δ+ε := by
        simp only [makeCI,if_pos ht]
        exact ⟨by linarith [hbr.1],by linarith [hbr.2.1],by linarith [hbr.2.2]⟩
      simp only [e,eL,eU,ind,hl,hu,heq,and_self,not_true_eq_false,if_false,add_zero,le_refl]
    all_goals
      have h2 : e (makeCI ε l u) ≤ 1 := by simp only [e,ind]; split <;> norm_num
      apply h2.trans
      simp only [eL,eU,ind,hl,hu,not_true_eq_false,not_false_eq_true,if_false,if_true] <;> norm_num
  change (a.zip b (makeCI ε)).eval P e ≤ _
  rw [Seeded.eval_zip]
  calc
    _ ≤ a.eval P (fun l => b.eval P (fun u => eL l + eU u)) :=
      Seeded.eval_mono _ _ _ _ fun l => Seeded.eval_mono _ _ _ _ fun u => H l u
    _ = a.eval P eL + b.eval P eU := by
      simp only [Seeded.eval_add,Seeded.eval_const]
    _ ≤ _ := by
      have h1 : a.eval P eL ≤ (7/8:ℝ)^k :=
        estimate_fail P τ Δ ε q m J N B k hm hN hB hk hd he hscale hvariance hcost hbias hq
      have h2 : b.eval P eU ≤ (7/8:ℝ)^k :=
        estimate_fail P (τ-Δ) Δ ε q m J N B k hm hN hB hk hd he hscale hvariance hcost hbias hq
      linarith only [h1,h2]

end PairedDiscordance
#print axioms PairedDiscordance.finite_panel_comparison_upper
