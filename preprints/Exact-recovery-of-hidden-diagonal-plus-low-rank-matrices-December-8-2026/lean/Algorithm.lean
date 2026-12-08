import Recovery

open scoped BigOperators
open Matrix
namespace CommProbe
variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I]

noncomputable def skewComplete {m : ℕ} (X Y : Matrix I (Fin m) F) : Matrix I I F := by
  classical
  exact if h : ∃ U : Matrix (Fin m) I F, (Y*U)ᵀ = -(Y*U) ∧ (Y*U)*X = Y
    then Y * Classical.choose h else 0

theorem skewComplete_correct (K : Matrix I I F) (hK : Kᵀ = -K) {m : ℕ}
    (X : Matrix I (Fin m) F) (h : Spans K X) :
    skewComplete X (K * X) = K := by
  classical
  obtain ⟨U, hU⟩ := h
  let Y := K * X
  have hex : ∃ U' : Matrix (Fin m) I F, (Y*U')ᵀ = -(Y*U') ∧ (Y*U')*X = Y := by
    refine ⟨U, ?_, ?_⟩ <;> change _ <;> unfold Y <;> rw [hU]
    exact hK
  have hspec := Classical.choose_spec hex
  change skewComplete X Y = _
  unfold skewComplete
  rw [dif_pos hex]
  symm
  apply from_skew_span K (Y * Classical.choose hex) X
    hK hspec.1 hspec.2.symm U (Classical.choose hex) hU
  rw [hspec.2]

def offDiagonal (K : Matrix I I F) (s : I → F) (i j : I) : F :=
  K i j / (s j - s i)

def unshift (K : Matrix I I F) (s x y : I → F) : Matrix I I F :=
  Matrix.of fun i j => if i = j
    then (y i - ∑ k ∈ (Finset.univ.erase i), offDiagonal K s i k * x k) / x i
    else offDiagonal K s i j

theorem unshift_correct (A : Matrix I I F) (s x : I → F) (hs : Function.Injective s)
    (hx : ∀ i, x i ≠ 0) : unshift (displacement A s) s x (A *ᵥ x) = A := by
  classical
  have hoff (i j : I) (h : i ≠ j) : offDiagonal (displacement A s) s i j = A i j := by
    simp [offDiagonal, displacement, mul_div_cancel_right₀,
      sub_ne_zero.mpr (fun he => h (hs he).symm)]
  ext i j
  simp only [unshift, Matrix.of_apply]
  by_cases hij : i = j
  · subst j
    simp only [ite_true, Matrix.mulVec, dotProduct]
    have he : ∑ k ∈ (Finset.univ.erase i), offDiagonal (displacement A s) s i k * x k =
        ∑ k ∈ (Finset.univ.erase i), A i k * x k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hoff i k (Finset.ne_of_mem_erase hk).symm]
    rw [he, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp [mul_div_cancel_right₀, hx i]
  · simpa [hij] using hoff i j hij

/-- Turn m+1 consecutive true replies into m displacement replies. -/
def differenceReplies {m : ℕ} (s : I → F) (Z : Matrix I (Fin (m+1)) F) :
    Matrix I (Fin m) F :=
  Matrix.of fun i b => Z i b.succ - s i * Z i b.castSucc

theorem difference_correct (A : Matrix I I F) (c : I → ℕ) (s : I → F) (m : ℕ) (t : F) :
    differenceReplies s (A * trajectory c s (m+1) t) =
      displacement A s * trajectory c s m t := by
  ext i b
  simpa [differenceReplies, Matrix.mul_apply, Matrix.mulVec, dotProduct, trajectory,
    pow_succ, mul_assoc, mul_left_comm, mul_comm] using
    (simulate A s (fun j => s j ^ b.val * t ^ c j) i).symm

noncomputable def recover (c : I → ℕ) (s : I → F) {m : ℕ} (t : F)
    (Z : Matrix I (Fin (m+1)) F) : Matrix I I F :=
  unshift (skewComplete (trajectory c s m t) (differenceReplies s Z))
    s (moment c t) (fun i => Z i 0)

theorem recover_correct (A : Matrix I I F) (hA : Aᵀ = A) (c : I → ℕ)
    (s : I → F) (hs : Function.Injective s) (m : ℕ) (t : F) (ht : t ≠ 0)
    (hg : Spans (displacement A s) (trajectory c s m t)) :
    recover c s t (A * trajectory c s (m+1) t) = A := by
  unfold recover
  rw [difference_correct, skewComplete_correct _ (displacement_skew A s hA) _ hg]
  have hfirst : (fun i => (A * trajectory c s (m+1) t) i 0) = A *ᵥ moment c t := by
    funext i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, trajectory, moment]
  rw [hfirst]
  exact unshift_correct A s (moment c t) hs (fun i => pow_ne_zero (c i) ht)

theorem recovery_bad_seeds (A : Matrix I I F) (hA : Aᵀ = A) (c : I → ℕ)
    (hc : Function.Injective c) (s : I → F) (hs : Function.Injective s)
    (m d : ℕ) (hd : ∀ i, c i ≤ d) (hm : Module.finrank F (image (displacement A s)) ≤ m)
    (T : Finset F) (hzero : 0 ∉ T) : by classical exact
    (T.filter (fun t => recover c s t (A * trajectory c s (m+1) t) ≠ A)).card ≤ m*d := by
  classical
  apply le_trans (Finset.card_le_card (t := T.filter
    (fun t => ¬ Spans (displacement A s) (trajectory c s m t))) ?_)
    (bad_trajectory_count _ (displacement_skew A s hA) c hc s hs m d hd hm T)
  intro t ht
  obtain ⟨htT, htne⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨htT, fun hg =>
    htne (recover_correct A hA c s hs m t (fun h => hzero (h ▸ htT)) hg)⟩

end CommProbe
