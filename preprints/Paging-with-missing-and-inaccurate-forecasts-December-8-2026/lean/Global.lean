import Timeline
import Robust
import TraceIndex

open Finset
noncomputable section
namespace MixedPaging
open AutoMath.PassivePaging

lemma zero_clean_exact (T : Tape) (xs : List Step) (quota r : ℕ) (M : ℕ→Mode)
    (h : nClean xs=0) : exactPhase T quota xs r ∅ M=0 := by
  induction xs generalizing r with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | clean => simp [nClean] at h
    | old => simp [exactPhase,move, ih _ (by simpa [nClean] using h)]

def quotaFor (k : ℕ) := 1+Nat.log 2 k
lemma quota_adequate (c k : ℕ) : weight c k ≤ (quotaFor k:ℝ) := by
  unfold quotaFor weight
  exact_mod_cast (show Nat.log 2 (k/c) ≤ 1+Nat.log 2 k from
    (Nat.log_mono_right (Nat.div_le_self _ _)).trans (by omega))

structure CompletePhases (k N : ℕ) where
  chunks : ℕ→List ℕ
  offline : ℕ→ℕ
  cache : ℕ→Finset ℕ
  full : ∀ i≤N, (chunks i).toFinset.card=k
  demand : ∀ i≤N, DemandRun k (cache i) (chunks i) (cache (i+1)) (offline i)

def clean {k N : ℕ} (P : CompletePhases k N) (i : ℕ) : ℕ :=
  ((P.chunks (i+1)).toFinset \ (P.chunks i).toFinset).card

def scripts {k N : ℕ} (P : CompletePhases k N) (i : ℕ) : List Step :=
  phaseScript (P.chunks i).toFinset (P.chunks (i+1))

def horizonSize {k N : ℕ} (P : CompletePhases k N) (i : ℕ) := k-clean P i

lemma hscript {k N : ℕ} (P : CompletePhases k N) (i : ℕ) (hi : i<N) :
    nClean (scripts P i)=clean P i ∧
      nOld (scripts P i)=horizonSize P i ∧ clean P i+horizonSize P i=k := by
  have h := phaseScript_clean (P.chunks i).toFinset (P.chunks (i+1))
  have hh := phaseScript_total (P.chunks i).toFinset (P.chunks (i+1))
  rw [P.full (i+1) (by omega)] at hh
  change nClean (scripts P i)=clean P i at h
  change nClean (scripts P i)+nOld (scripts P i)=k at hh
  unfold horizonSize
  omega

def avgCost (p : ℚ) {k N : ℕ} (P : CompletePhases k N) (i W : ℕ)
    (A : ∀ xs : List Bool, Horizon xs (clean P i) (horizonSize P i) W) : ℝ :=
  maskMean p (horizonSize P i) (fun xs => exactPhase (A xs).tape (quotaFor k)
    (scripts P i) k ∅ (fun _=>.uniform))

def avgErrors (p : ℚ) {k N : ℕ} (P : CompletePhases k N) (i W : ℕ)
    (A : ∀ xs : List Bool, Horizon xs (clean P i) (horizonSize P i) W) : ℝ :=
  maskMean p (horizonSize P i) (fun xs=>(wrong (A xs):ℝ))

lemma avgCost_estimates (p : ℚ) (hp : 0≤p) (hp1 : p≤1) (d k N i W : ℕ)
    (hd : 0<d) (hp_d : 2≤(d:ℚ)*p) (P : CompletePhases k N) (hi : i<N)
    (A : ∀ xs : List Bool, Horizon xs (clean P i) (horizonSize P i) W) :
    avgCost p P i W A ≤
      (clean P i:ℝ)*(19+4*(Nat.log 2 (2+d+2*W):ℝ)) + 9*avgErrors p P i W A ∧
    avgCost p P i W A ≤ (clean P i:ℝ)*(7+5*(Nat.log 2 k:ℝ)) := by
  obtain ⟨hclean,hold,hsize⟩ := hscript P i hi
  have he : 0≤avgErrors p P i W A := by
    unfold avgErrors
    rw [← maskMean_constant p 0 (horizonSize P i)]
    apply maskMean_mono p hp hp1
    intro xs _
    positivity
  by_cases hc : clean P i=0
  · have h0 : avgCost p P i W A=0 := by
      unfold avgCost
      have hh : (fun xs=>exactPhase (A xs).tape (quotaFor k) (scripts P i) k ∅ (fun _=>.uniform))
          = fun _=> (0:ℝ) := by
        funext xs
        exact zero_clean_exact _ _ _ _ _ (hclean.trans hc)
      rw [hh,maskMean_constant]
    rw [h0,hc]
    constructor <;> simp <;> linarith
  have hpos : 0<clean P i := by omega
  constructor
  · have hq : weight (clean P i) (clean P i+horizonSize P i) ≤ (quotaFor k:ℝ) := by
      rw [hsize]; exact quota_adequate _ _
    have hh := tolerant_horizon p hp hp1 d (clean P i) (horizonSize P i) (quotaFor k) W
      hd hp_d hpos hq (scripts P i) hclean hold.le A (fun _=>.uniform)
    rw [hsize] at hh
    exact hh
  · unfold avgCost
    rw [← maskMean_constant p ((clean P i:ℝ)*(7+5*(Nat.log 2 k:ℝ))) (horizonSize P i)]
    apply maskMean_mono p hp hp1
    intro xs _
    exact (robust_phase (A xs).tape (clean P i) k (quotaFor k) (scripts P i)
      (fun _=>.uniform) hpos (quota_adequate _ _) hclean (by omega)).trans
      (mul_le_mul_of_nonneg_left (by
        have hw : weight (clean P i) k ≤ (Nat.log 2 k:ℝ) := by
          unfold weight
          exact_mod_cast Nat.log_mono_right (Nat.div_le_self k (clean P i))
        simp only [quotaFor,Nat.cast_add,Nat.cast_one]
        linarith) (by positivity))

theorem both_trace_guarantees (p : ℚ) (hp : 0≤p) (hp1 : p≤1) (d k N W : ℕ)
    (hd : 0<d) (hp_d : 2≤(d:ℚ)*p) (P : CompletePhases k N)
    (A : ∀ i (xs : List Bool), Horizon xs (clean P i) (horizonSize P i) W) :
    let algebra := (2*k:ℕ) + ∑ i∈range N, avgCost p P i W (A i)
    let off := ∑ i∈range (N+1), (P.offline i:ℝ)
    let errors := ∑ i∈range N, avgErrors p P i W (A i)
    algebra ≤ (2*k:ℕ)+2*(19+4*(Nat.log 2 (2+d+2*W):ℝ))*off + 9*errors ∧
    algebra ≤ (2*k:ℕ)+2*(7+5*(Nat.log 2 k:ℝ))*off := by
  have hpair : ∀ i<N, clean P i≤ P.offline i+P.offline (i+1) := by
    intro i hi
    exact adjacent_clean_charge (P.demand i (by omega)) (P.demand (i+1) (by omega))
      (P.full i (by omega)) rfl
  constructor
  · have hh := global_upper N k P.offline (clean P)
      (fun i => avgCost p P i W (A i)-9*avgErrors p P i W (A i))
      (19+4*(Nat.log 2 (2+d+2*W):ℝ)) (by positivity) hpair
      (fun i hi => by
        have h := (avgCost_estimates p hp hp1 d k N i W hd hp_d P hi (A i)).1
        dsimp
        linarith)
    rw [sum_sub_distrib,←mul_sum] at hh
    linarith
  · exact global_upper N k P.offline (clean P)
      (fun i=>avgCost p P i W (A i)) (7+5*(Nat.log 2 k:ℝ)) (by positivity) hpair
      (fun i hi=> (avgCost_estimates p hp hp1 d k N i W hd hp_d P hi (A i)).2.trans_eq (mul_comm _ _))

#print axioms both_trace_guarantees
end MixedPaging
