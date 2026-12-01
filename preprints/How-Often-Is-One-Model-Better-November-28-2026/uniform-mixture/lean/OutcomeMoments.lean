import WalkMoments
import PilotSampling

noncomputable section
open scoped BigOperators
namespace PairedDiscordance

def signed (o : Outcome) : ℝ := if o=0 then 1 else if o=1 then -1 else 0

@[simp] theorem signed_zero : signed 0=1 := by simp [signed]
@[simp] theorem signed_one : signed 1= -1 := by simp [signed]
@[simp] theorem signed_two : signed 2=0 := by
  simp [signed,show (2:Outcome) ≠ 0 by decide,show (2:Outcome) ≠ 1 by decide]
@[simp] theorem signed_three : signed 3=0 := by
  simp [signed,show (3:Outcome) ≠ 0 by decide,show (3:Outcome) ≠ 1 by decide]

theorem signed_bounds (o : Outcome) : -1 ≤ signed o ∧ signed o ≤ 1 := by
  unfold signed
  split_ifs <;> norm_num

variable {T : Type*}

theorem discordance_bounds (p : OutcomeLaw T) (i : T) : 0 ≤ discordance p i ∧ discordance p i ≤ 1 := by
  have hp := p.total i
  rw [Fin.sum_univ_four] at hp
  unfold discordance
  constructor
  · exact add_nonneg (p.nonneg i _) (p.nonneg i _)
  · linarith [p.nonneg i 2,p.nonneg i 3]

theorem signed_mean (p : OutcomeLaw T) (i : T) :
    (∑ o,p.mass i o*signed o)=pairedMean p i := by
  rw [Fin.sum_univ_four]
  simp only [signed_zero,signed_one,signed_two,signed_three,pairedMean]
  ring

theorem signed_second (p : OutcomeLaw T) (i : T) :
    (∑ o,p.mass i o*(signed o)^2)=discordance p i := by
  rw [Fin.sum_univ_four]
  simp only [signed_zero,signed_one,signed_two,signed_three,discordance]
  ring

theorem centered_mean_zero (p : OutcomeLaw T) (i : T) :
    (∑ o,p.mass i o*(signed o-pairedMean p i))=0 := by
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,p.total,one_mul,signed_mean,sub_self]

theorem centered_second (p : OutcomeLaw T) (i : T) :
    (∑ o,p.mass i o*(signed o-pairedMean p i)^2) = discordance p i-(pairedMean p i)^2 := by
  let M := pairedMean p i
  have hx (o : Outcome) : p.mass i o*(signed o-M)^2 =
      (p.mass i o*(signed o)^2+M^2*p.mass i o)-(2*M)*(p.mass i o*signed o) := by ring
  change (∑ o,p.mass i o*(signed o-M)^2) = _ - M^2
  simp only [hx,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    p.total,signed_mean,signed_second,mul_one]
  change discordance p i+M^2-2*M*M = discordance p i-M^2
  ring

def pairMass (p : OutcomeLaw T) (i : T) (op : Outcome × Outcome) : ℝ :=
  p.mass i op.1*p.mass i op.2

def diffVal (op : Outcome × Outcome) : ℝ := signed op.1 - signed op.2

theorem pairMass_nonneg (p : OutcomeLaw T) (i : T) (op : Outcome × Outcome) :
    0 ≤ pairMass p i op := mul_nonneg (p.nonneg i _) (p.nonneg i _)

theorem pairMass_total (p : OutcomeLaw T) (i : T) :
    (∑ op,pairMass p i op)=1 := by
  rw [Fintype.sum_prod_type]
  simp only [pairMass,← Finset.mul_sum,p.total,mul_one]

theorem diff_mean (p : OutcomeLaw T) (i : T) :
    (∑ op,pairMass p i op*diffVal op)=0 := by
  rw [Fintype.sum_prod_type]
  simp only [pairMass,diffVal,mul_sub]
  have he (o : Outcome) :
      (∑ v, p.mass i o*p.mass i v*signed o) = p.mass i o*signed o := by
    simp_rw [mul_right_comm (p.mass i o),← Finset.mul_sum,p.total,mul_one]
  simp only [Finset.sum_sub_distrib,he,mul_assoc,← Finset.mul_sum,signed_mean,
    ← Finset.sum_mul,p.total,one_mul,sub_self]

theorem diff_second (p : OutcomeLaw T) (i : T) :
    (∑ op,pairMass p i op*(diffVal op)^2)=2*(discordance p i-(pairedMean p i)^2) := by
  rw [Fintype.sum_prod_type]
  have hf (o v : Outcome) :
      pairMass p i (o,v)*(diffVal (o,v))^2 =
        p.mass i o*(signed o)^2 * p.mass i v +
        p.mass i o*(p.mass i v*(signed v)^2) -
        (2*(p.mass i o*signed o))*(p.mass i v*signed v) := by
    simp only [pairMass,diffVal]
    ring
  simp only [hf,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,p.total,
    mul_one,signed_second,signed_mean]
  have E : (∑ o, 2*(p.mass i o*signed o)*pairedMean p i)=2*(pairedMean p i)^2 := by
    simp only [← Finset.sum_mul,← Finset.mul_sum,signed_mean]; ring
  simp only [E,← Finset.sum_mul,p.total,one_mul]
  ring

theorem diff_fourth_le (p : OutcomeLaw T) (i : T) :
    (∑ op,pairMass p i op*(diffVal op)^4) ≤ 8*discordance p i := by
  have H (op : Outcome × Outcome) : (diffVal op)^2 ≤ 4 := by
    have h₀ := signed_bounds op.1
    have h₁ := signed_bounds op.2
    have hh : |diffVal op| ≤ 2 := by
      unfold diffVal
      exact abs_le.mpr ⟨by linarith [h₀.1,h₁.2],by linarith [h₀.2,h₁.1]⟩
    have H := sq_le_sq.mpr (show |diffVal op| ≤ |(2:ℝ)| by simpa using hh)
    nlinarith only [H]
  calc
    _ ≤ ∑ op,pairMass p i op*(4*(diffVal op)^2) := by
      apply Finset.sum_le_sum
      intro op _
      apply mul_le_mul_of_nonneg_left _ (pairMass_nonneg p i op)
      have E := mul_le_mul_of_nonneg_right (H op) (sq_nonneg (diffVal op))
      nlinarith only [E]
    _ = 4*(∑ op,pairMass p i op*(diffVal op)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro op _
      ring
    _ ≤ _ := by rw [diff_second]; nlinarith only [sq_nonneg (pairedMean p i)]

theorem diff_walk_fourth_le (p : OutcomeLaw T) (i : T) (b : ℕ) :
    walk (pairMass p i) diffVal b (fun z => z^4) ≤
      12*(b:ℝ)^2*(discordance p i)^2 + 8*(b:ℝ)*discordance p i := by
  rw [walk_fourth _ _ (pairMass_total p i) (diff_mean p i) _ _ (diff_second p i) rfl]
  let v := discordance p i
  let u := 2*(v-(pairedMean p i)^2)
  have hu : 0 ≤ u := by rw [show u=2*(discordance p i-(pairedMean p i)^2) by rfl,← diff_second p i]
                        exact Finset.sum_nonneg fun o _ => mul_nonneg (pairMass_nonneg p i o) (sq_nonneg _)
  have huv : u ≤ 2*v := by dsimp [u]; nlinarith only [sq_nonneg (pairedMean p i)]
  have huu := pow_le_pow_left₀ hu huv 2
  have hun := mul_le_mul_of_nonneg_left (diff_fourth_le p i) (Nat.cast_nonneg b)
  cases b with
  | zero => norm_num
  | succ b =>
    have HB : 0 ≤ 3*(b.succ:ℝ)*((b.succ:ℝ)-1) := by push_cast; simp; positivity
    have H₁ := mul_le_mul_of_nonneg_left huu HB
    have H₂ := mul_nonneg (show 0 ≤ (b.succ:ℝ) by positivity) (sq_nonneg v)
    change (b.succ:ℝ)*(∑ op,pairMass p i op*(diffVal op)^4) +
      3*(b.succ:ℝ)*((b.succ:ℝ)-1)*u^2 ≤ 12*(b.succ:ℝ)^2*v^2+8*(b.succ:ℝ)*v
    change (b.succ:ℝ)*(∑ op,pairMass p i op*(diffVal op)^4) ≤ (b.succ:ℝ)*(8*v) at hun
    nlinarith only [H₁,H₂,hun]

end PairedDiscordance
#print axioms PairedDiscordance.diff_walk_fourth_le
