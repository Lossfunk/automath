import Erasure

open Finset
open scoped BigOperators
noncomputable section
namespace AutoMath.PassivePaging

lemma log_two_affine (a ell : ℕ) : Nat.log 2 a ≤ ell+a/2^ell := by
  induction ell generalizing a with
  | zero => simpa using Nat.log_le_self 2 a
  | succ ell ih =>
    by_cases h : 2≤a
    · rw [Nat.log_of_one_lt_of_le (by decide : 1<2) h]
      have he := ih (a/2)
      rw [Nat.div_div_eq_div_mul] at he
      rw [pow_succ, Nat.mul_comm (2^ell) 2]
      omega
    · rw [Nat.log_of_lt (by omega : a<2)]
      exact Nat.zero_le _

lemma weight_affine (c b ell : ℕ) (hc : 0<c) :
    weight c b ≤ (ell:ℝ)+(b:ℝ)/((c:ℝ)*((2:ℕ)^ell:ℕ)) := by
  have hk : 0<c*2^ell := Nat.mul_pos hc (pow_pos (by decide) _)
  have ha := log_two_affine (b/c) ell
  rw [Nat.div_div_eq_div_mul] at ha
  have hh : ((b/(c*2^ell):ℕ):ℝ)≤(b:ℝ)/((c:ℝ)*((2:ℕ)^ell:ℕ)) := by
    have hpositive : (0:ℝ)<(c:ℝ)*((2:ℕ)^ell:ℕ) := by exact_mod_cast hk
    apply (le_div_iff₀ hpositive).2
    exact_mod_cast Nat.div_mul_le_self b (c*2^ell)
  have hcast : weight c b ≤ (ell:ℝ)+((b/(c*2^ell):ℕ):ℝ) := by unfold weight; exact_mod_cast ha
  linarith

def passivePhase (F : Fallback) (p : ℝ) (c k : ℕ) (D : Finset ℕ) (xs : List Step) : ℝ :=
  avgMask p (k-c) c (fun A=>phaseCost F (D∪A) xs k ∅)

theorem passive_phase_dyadic (p : ℝ) (hp : 0<p) (hp1 : p≤1) (ell : ℕ)
    (hpow : 1≤p*((2:ℕ)^ell:ℕ)) (c k : ℕ) (hc : 0<c) (hck : c≤k)
    (F : Fallback) (D : Finset ℕ) (xs : List Step) (hC : nClean xs=c) (hO : nOld xs+c≤k) :
    passivePhase F p c k D xs ≤ (c:ℝ)*(13+4*(ell:ℝ)) := by
  let P : ℝ := ((2:ℕ)^ell:ℕ)
  have hpP : 0<P := by dsimp [P]; exact_mod_cast (pow_pos (by decide : 0<(2:ℕ)) ell)
  have hcc : (0:ℝ)<c := by exact_mod_cast hc
  have hcP : (0:ℝ)<(c:ℝ)*P := mul_pos hcc hpP
  have hPP : 1≤P := by
    dsimp [P]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (pow_ne_zero ell (by decide : (2:ℕ)≠0))
  have hoP : 1/p≤P := (div_le_iff₀ hp).2 (by simpa [mul_comm,P] using hpow)
  unfold passivePhase
  apply le_trans (avgmask_mono p hp.le hp1 (k-c) c _ (fun S =>
    (c:ℝ)*(5+4*((ell:ℝ)+(c+(scan S (k-c) c c:ℕ))/((c:ℝ)*P)))) _)
  · have hmean := mean_scan_le p hp hp1 (k-c) c c
    have he (S : Finset ℕ) : (c:ℝ)*(5+4*((ell:ℝ)+(c+(scan S (k-c) c c:ℕ))/((c:ℝ)*P))) =
        (c:ℝ)*(5+4*ell)+4*(c:ℝ)/P+(4/P)*(scan S (k-c) c c:ℕ) := by
      field_simp [ne_of_gt hcc,ne_of_gt hpP]
      ring
    simp_rw [he]
    rw [avgmask_add,avgmask_const,avgmask_mul]
    have h1 := mul_le_mul_of_nonneg_left hmean (show 0≤4/P by positivity)
    have h2 : 4*(c:ℝ)/P ≤ 4*(c:ℝ) := (div_le_iff₀ hpP).2 (by nlinarith)
    have h3 : (4/P)*((c:ℝ)/p)≤4*(c:ℝ) := by
      have he : (4/P)*((c:ℝ)/p)=4*(c:ℝ)*((1/p)/P) := by ring
      rw [he]
      have ht : (1/p)/P≤1 := (div_le_iff₀ hpP).2 (by simpa using hoP)
      nlinarith
    nlinarith
  · intro S _
    let b := c+scan S (k-c) c c
    have hB : k≤b ∨ c≤((D∪S).filter (fun q=>q<b)).card := by
      rcases scan_cert S (k-c) c c with h|h
      · left
        dsimp [b]
        omega
      · right
        apply h.trans
        apply card_le_card
        intro q hq
        have hh := mem_filter.mp hq
        exact mem_filter.mpr ⟨mem_union.mpr (Or.inr hh.1),hh.2.2⟩
    have hh := phase_bound c k b hc F (D∪S) xs hC hO hB
    have hv := weight_affine c b ell hc
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ hcc.le
    simp only [b,Nat.cast_add] at hv
    exact by dsimp [P]; linarith

theorem phase_capacity_bound (p : ℝ) (hp : 0<p) (hp1 : p≤1)
    (c k : ℕ) (hc : 0<c) (F : Fallback) (D : Finset ℕ) (xs : List Step) (hC : nClean xs=c) (hO : nOld xs+c≤k) :
    passivePhase F p c k D xs ≤ (c:ℝ)*(5+4*weight c k) := by
  unfold passivePhase
  have h := avgmask_mono p hp.le hp1 (k-c) c
    (fun A=>phaseCost F (D∪A) xs k ∅) (fun _=>(c:ℝ)*(5+4*weight c k))
    (fun S _=>phase_bound c k k hc F (D∪S) xs hC hO (Or.inl le_rfl))
  rwa [avgmask_const] at h

#print axioms passive_phase_dyadic
#print axioms phase_capacity_bound
end AutoMath.PassivePaging
