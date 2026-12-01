import PolicyLaw
import PilotAverage

noncomputable section
open scoped BigOperators
namespace UniformPolicy
open PairedDiscordance
variable {T : Type}

def jointDiscord (L : QueryLaw T SignedPair) (i : T) : ℝ :=
  ∑ o, if nonzeroPair o=1 then L.mass i o else 0

theorem nonzero_cases (o : SignedPair) : nonzeroPair o=0 ∨ nonzeroPair o=1 := by
  unfold nonzeroPair
  split <;> simp

theorem jointDiscord_bounds (L : QueryLaw T SignedPair) (i : T) :
    0 ≤ jointDiscord L i ∧ jointDiscord L i ≤1 := by
  constructor
  · apply Finset.sum_nonneg
    intro o _
    split <;> simp [L.nonneg]
  · rw [← L.total i]
    apply Finset.sum_le_sum
    intro o _
    split <;> simp [L.nonneg]

theorem jointDiscord_complement (L : QueryLaw T SignedPair) (i : T) :
    (∑ o, if nonzeroPair o=1 then 0 else L.mass i o)=1-jointDiscord L i := by
  rw [← L.total i, jointDiscord, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro o _
  split <;> simp [*]

theorem pilot_expect (L : QueryLaw T SignedPair) (i : T) (m : ℕ) (f : ℕ→ℝ) :
    (pilot i m).expect L f = ∑ k ∈ Finset.range (m+1), bin (jointDiscord L i) m k*f k := by
  induction m generalizing f with
  | zero => simp [pilot,Query.expect,bin]
  | succ m ih =>
    simp only [pilot,Query.expect_bind,Query.expect,ih,bin_convolution]
    let v := jointDiscord L i
    let a := ∑ k ∈ Finset.range (m+1), bin v m k*f k
    let b := ∑ k ∈ Finset.range (m+1), bin v m k*f (k+1)
    have e (o : SignedPair) :
        L.mass i o * (∑ k ∈ Finset.range (m+1), bin v m k*f (nonzeroPair o+k)) =
          (if nonzeroPair o=1 then 0 else L.mass i o)*a +
          (if nonzeroPair o=1 then L.mass i o else 0)*b := by
      rcases nonzero_cases o with h | h
      · simp [h,a]
      · simp [h,b,Nat.add_comm 1]
    simp only [v] at e
    simp only [e,Finset.sum_add_distrib,← Finset.sum_mul,jointDiscord_complement]
    rfl

theorem batch_expectDepth (L : QueryLaw T SignedPair) (i : T) (m : ℕ) (f : ℕ→Totals→ℝ) :
    (batch i m).expectDepth L f = (batch i m).expect L (fun u => f m u) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [batch,Query.expectDepth,Query.expect,Query.expect_bind,Query.expectDepth_bind,ih,zero_add,add_zero]

theorem pilot_expectDepth (L : QueryLaw T SignedPair) (i : T) (m : ℕ) (f : ℕ→ℕ→ℝ) :
    (pilot i m).expectDepth L f = (pilot i m).expect L (fun u => f m u) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [pilot,Query.expectDepth,Query.expect,Query.expect_bind,Query.expectDepth_bind,ih,zero_add,add_zero]

theorem expect_const (L : QueryLaw T SignedPair) {Y : Type} (q : Query T SignedPair Y) (c : ℝ) :
    q.expect L (fun _ => c)=c := by
  induction q with
  | pure y => rfl
  | ask i g ih => simp only [Query.expect,ih,← Finset.sum_mul,L.total,one_mul]

theorem vectorLevel_cost (L : QueryLaw T SignedPair) (i : T) (origin Δ : ℝ) (m u : ℕ) :
    (vectorLevel i origin Δ m u).expectDepth L (fun d _ => (d:ℝ)) =
      (m:ℝ)+(2:ℝ)^u*((m:ℝ)+(m:ℝ)^2*jointDiscord L i) := by
  have h (n : ℕ) :
      (∑ k ∈ Finset.range (m+1), bin (jointDiscord L i) m k *
        ((m:ℝ)+(2:ℝ)^n*(condBatch m k:ℝ))) =
      (m:ℝ)+(2:ℝ)^n*((m:ℝ)+(m:ℝ)^2*jointDiscord L i) := by
    have hh (k : ℕ) : bin (jointDiscord L i) m k *((m:ℝ)+(2:ℝ)^n*(condBatch m k:ℝ)) =
        bin (jointDiscord L i) m k*(m:ℝ)+(2:ℝ)^n*(bin (jointDiscord L i) m k*(condBatch m k:ℝ)) := by ring
    simp only [hh,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
      bin_total,one_mul,show (∑ k ∈ Finset.range (m+1),bin (jointDiscord L i) m k*(condBatch m k:ℝ)) = _ from bin_base_cost (jointDiscord L i) m]
  cases u with
  | zero =>
    simp only [vectorLevel,Query.expectDepth_bind,pilot_expectDepth,batch_expectDepth,Query.expectDepth,
      add_zero,expect_const,pilot_expect,Nat.cast_add,condBatch]
    simpa only [pow_zero,one_mul] using h 0
  | succ u =>
    simp only [vectorLevel,Query.expectDepth_bind,pilot_expectDepth,batch_expectDepth,Query.expectDepth,
      add_zero,expect_const,pilot_expect,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      condBatch]
    have e (k : ℕ) : (m:ℝ)+(condBatch m k:ℝ)*2^u+(condBatch m k:ℝ)*2^u =
      (m:ℝ)+(2:ℝ)^(u+1)*(condBatch m k:ℝ) := by rw [pow_succ]; ring
    refine (Finset.sum_congr rfl (fun k _ => ?_)).trans (h (u+1))
    congr 1
    push_cast [condBatch]
    norm_num [pow_succ]
    ring

theorem vectorLevel_expect_base (L : QueryLaw T SignedPair) (i : T) (m : ℕ)
    (origin Δ : ℝ) (F : (ℝ→ℝ)→ℝ) :
    (vectorLevel i origin Δ m 0).expect L F =
      ∑ k ∈ Finset.range (m+1),bin (jointDiscord L i) m k *
      (batch i (condBatch m k)).expect L
        (fun x => F (fun t => smoothed origin Δ (denomMix (condBatch m k) x t))) := by
  simp only [vectorLevel,Query.expect_bind,Query.expect,pilot_expect]

theorem vectorLevel_expect_succ (L : QueryLaw T SignedPair) (i : T) (m u : ℕ)
    (origin Δ : ℝ) (F : (ℝ→ℝ)→ℝ) :
    (vectorLevel i origin Δ m (u+1)).expect L F =
      ∑ k ∈ Finset.range (m+1),bin (jointDiscord L i) m k *
      let b := condBatch m k*2^u
      (batch i b).expect L (fun x => (batch i b).expect L
        (fun y => F (fun t => UniformPolicy.correction origin Δ (denomMix b x t) (denomMix b y t)))) := by
  simp only [vectorLevel,Query.expect_bind,Query.expect,pilot_expect]

end UniformPolicy
#print axioms UniformPolicy.vectorLevel_cost
#print axioms UniformPolicy.vectorLevel_expect_succ
