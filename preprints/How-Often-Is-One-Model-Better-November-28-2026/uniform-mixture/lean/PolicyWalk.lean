import PolicyPilot

noncomputable section
open scoped BigOperators
namespace UniformPolicy
open PairedDiscordance
variable {T : Type} {A : Type*} [Fintype A]

theorem batch_project (L : QueryLaw T SignedPair) (i : T) (m : ℕ)
    (π : Totals→ℝ) (h0 : π zeroTotals=0)
    (hadd : ∀ x y,π (addTotals x y)=π x+π y) (f : ℝ→ℝ) :
    (batch i m).expect L (fun y => f (π y)) = PairedDiscordance.walk (L.mass i) (π ∘ observe) m f := by
  induction m generalizing f with
  | zero => simp [batch,Query.expect,PairedDiscordance.walk,h0]
  | succ m ih =>
    simp only [batch,Query.expect,Query.expect_bind,hadd,PairedDiscordance.walk,Function.comp_apply]
    apply Finset.sum_congr rfl
    intro o _
    exact congrArg (fun z => L.mass i o*z) (ih (fun z => f (π (observe o)+z)))

theorem walk_fin_sum {B : Type*} [Fintype B] (p x : A→ℝ) (n : ℕ) (f : B→ℝ→ℝ) :
    PairedDiscordance.walk p x n (fun y => ∑ j,f j y) = ∑ j,PairedDiscordance.walk p x n (f j) := by
  induction (Finset.univ : Finset B) using Finset.cons_induction with
  | empty => simp [PairedDiscordance.walk_const] ; induction n <;> simp [PairedDiscordance.walk, *]
  | cons j J hj ih =>
    simp only [Finset.sum_cons hj]
    rw [PairedDiscordance.walk_add p x n (f j) (fun y => ∑ k ∈ J, f k y),ih]

theorem walk_concat (p x : A→ℝ) (b c : ℕ) (F : ℝ→ℝ) :
    PairedDiscordance.walk p x b (fun u => PairedDiscordance.walk p x c (fun v => F (u+v))) = PairedDiscordance.walk p x (b+c) F := by
  induction b generalizing F with
  | zero => simp [PairedDiscordance.walk]
  | succ b ih =>
    rw [Nat.succ_add]
    simp only [PairedDiscordance.walk]
    apply Finset.sum_congr rfl
    intro o _
    have h : (fun u : ℝ => PairedDiscordance.walk p x c (fun v => F (x o+u+v))) =
        (fun u => PairedDiscordance.walk p x c (fun v => (fun z => F (x o+z)) (u+v))) := by
      simp [add_assoc]
    rw [h,ih (fun z => F (x o+z))]

def independentPair (p : A→ℝ) (q : A×A) : ℝ := p q.1*p q.2
def difference (x : A→ℝ) (q : A×A) : ℝ := x q.1-x q.2

theorem walk_two_diff (p x : A→ℝ) (n : ℕ) (F : ℝ→ℝ) :
    PairedDiscordance.walk p x n (fun u => PairedDiscordance.walk p x n (fun v => F (u-v))) =
      PairedDiscordance.walk (independentPair p) (difference x) n F := by
  induction n generalizing F with
  | zero => simp [PairedDiscordance.walk]
  | succ n ih =>
    simp only [PairedDiscordance.walk,Fintype.sum_prod_type,independentPair,difference]
    apply Finset.sum_congr rfl
    intro a _
    simp only [walk_fin_sum,PairedDiscordance.walk_smul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have h : (fun u : ℝ => PairedDiscordance.walk p x n (fun v => F (x a+u-(x b+v)))) =
        (fun u => PairedDiscordance.walk p x n (fun v => (fun z => F (x a-x b+z)) (u-v))) := by
      funext u
      congr 1
      funext v
      congr 1
      ring
    rw [h, ih (fun z => F (x a-x b+z))]
    ring

theorem independentPair_total (p : A→ℝ) (hp : (∑ o,p o)=1) :
    (∑ q, independentPair p q)=1 := by
  simp [independentPair,Fintype.sum_prod_type,← Finset.mul_sum,hp]

theorem difference_mean (p x : A→ℝ) (hp : (∑ o,p o)=1) :
    (∑ q, independentPair p q*difference x q)=0 := by
  rw [Fintype.sum_prod_type]
  simp only [independentPair,difference,mul_sub,Finset.sum_sub_distrib]
  have h (a b : A) : p a*p b*x a = (p a*x a)*p b := by ring
  simp only [h,mul_assoc,← Finset.mul_sum,← Finset.sum_mul,hp,mul_one,one_mul,sub_self]

theorem difference_second (p x : A→ℝ) (hp : (∑ o,p o)=1) :
    (∑ q, independentPair p q*(difference x q)^2) =
      2*((∑ o,p o*(x o)^2)-(∑ o,p o*x o)^2) := by
  rw [Fintype.sum_prod_type]
  have hf (o v : A) :
      independentPair p (o,v)*(difference x (o,v))^2 =
        p o*(x o)^2*p v + p o*(p v*(x v)^2) -
        (2*(p o*x o))*(p v*x v) := by simp only [independentPair,difference]; ring
  simp only [hf,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
    hp,mul_one,one_mul]
  ring

theorem difference_walk_fourth_bound (p x : A→ℝ) (hp : (∑ o,p o)=1)
    (hn : ∀ o,0≤p o) (hunit : ∀ o,|x o|≤1)
    (v : ℝ) (hv : (∑ o,p o*(x o)^2)≤v) (b : ℕ) :
    PairedDiscordance.walk (independentPair p) (difference x) b (fun z => z^4) ≤
      12*(b:ℝ)^2*v^2+8*(b:ℝ)*v := by
  let u := ∑ q,independentPair p q*(difference x q)^2
  let w := ∑ q,independentPair p q*(difference x q)^4
  have hu : 0≤u := Finset.sum_nonneg (fun q _ => mul_nonneg (mul_nonneg (hn q.1) (hn q.2)) (sq_nonneg _))
  have huv : u≤2*v := by
    dsimp [u]; rw [difference_second p x hp]
    nlinarith only [hv,sq_nonneg (∑ o,p o*x o)]
  have hw : w≤4*u := by
    rw [show 4*u=∑ q,independentPair p q*(4*(difference x q)^2) by
      dsimp [u]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _; ring]
    apply Finset.sum_le_sum
    intro q _
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hn q.1) (hn q.2))
    have hb₁ := abs_le.mp (hunit q.1)
    have hb₂ := abs_le.mp (hunit q.2)
    have hb : |difference x q|≤2 := abs_le.mpr ⟨by unfold difference; linarith only [hb₁.1,hb₂.2],
      by unfold difference; linarith only [hb₁.2,hb₂.1]⟩
    have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hs
    nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (difference x q))]
  rw [walk_fourth _ _ (independentPair_total p hp) (difference_mean p x hp) u w rfl rfl]
  have hs := pow_le_pow_left₀ hu huv 2
  have hx := mul_le_mul_of_nonneg_left (show w ≤ 8*v by linarith only [hw,huv]) (Nat.cast_nonneg b)
  cases b with
  | zero => norm_num
  | succ k =>
    have hb : 0 ≤ 3*(k.succ:ℝ)*((k.succ:ℝ)-1) := by push_cast; simp; positivity
    have hy := mul_le_mul_of_nonneg_left hs hb
    have hz := mul_nonneg (show 0≤(k.succ:ℝ) by positivity) (sq_nonneg v)
    nlinarith only [hx,hy,hz]

end UniformPolicy
#print axioms UniformPolicy.walk_two_diff
#print axioms UniformPolicy.difference_walk_fourth_bound
