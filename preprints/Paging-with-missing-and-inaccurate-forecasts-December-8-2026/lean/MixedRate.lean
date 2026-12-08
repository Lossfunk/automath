import Transfer
import PrefixBound

noncomputable section
namespace MixedPaging
open AutoMath.PassivePaging
open Finset

def maskMean (p : ℚ) : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => (1-(p:ℝ))*maskMean p n (fun xs=>f (false::xs))
      + (p:ℝ)*maskMean p n (fun xs=>f (true::xs))

lemma maskMean_constant (p : ℚ) (x : ℝ) (n : ℕ) :
    maskMean p n (fun _=>x)=x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [maskMean,ih]; ring

lemma maskMean_linear (p : ℚ) (n : ℕ) (f g : List Bool→ℝ) (u v : ℝ) :
    maskMean p n (fun xs=>u*f xs+v*g xs) =
    u*maskMean p n f+v*maskMean p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [maskMean]
    rw [ih (fun xs=>f (false::xs)) (fun xs=>g (false::xs)),
        ih (fun xs=>f (true::xs)) (fun xs=>g (true::xs))]
    ring

lemma maskMean_cast (p : ℚ) (n : ℕ) (f : List Bool→ℚ) :
    maskMean p n (fun xs=>(f xs:ℝ)) = (maskAvg p n f:ℝ) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [maskMean,maskAvg]
    rw [ih (fun xs=>f (false::xs)), ih (fun xs=>f (true::xs))]
    norm_cast

lemma maskMean_mono (p : ℚ) (hp : 0≤p) (hp1 : p≤1) (n : ℕ)
    (f g : List Bool → ℝ)
    (h : ∀ xs, xs.length=n → f xs≤g xs) :
    maskMean p n f≤maskMean p n g := by
  have h0 : (0:ℝ)≤(p:ℝ) := by exact_mod_cast hp
  have h1 : (p:ℝ)≤1 := by exact_mod_cast hp1
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [maskMean]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (ih _ _ (fun xs hx=>h _ (by simpa))) (by linarith)
    · exact mul_le_mul_of_nonneg_left (ih _ _ (fun xs hx=>h _ (by simpa))) h0

/-- Bernoulli coverage plus mask-dependent corruption, for a full compressed
phase. Actual per-tape policy is exactPhase, not an arbitrary cost envelope. -/
theorem mixed_phase_rate (p : ℚ) (hp : 0≤p) (hp1 : p≤1) (d c k quota W n : ℕ)
    (hd : 0<d) (hp_d : 2≤(d:ℚ)*p) (hc : 0<c) (hq : weight c k≤(quota:ℝ))
    (script : List Step) (hclean : nClean script=c) (hold : nOld script+c≤k)
    (T : List Bool→Tape) (b S e : List Bool→ℕ) (M : ℕ→Mode)
    (hcert : ∀ xs, xs.length=n →
      validTape (T xs) (b xs) c k ∧ badLeft (T xs) k ≤ e xs+c ∧ b xs≤c+S xs+2*W ∧
      S xs≤n ∧ (S xs=0 ∨ countMask (xs.take (S xs-1))<c+e xs)) :
    maskMean p n (fun xs=>exactPhase (T xs) quota script k ∅ M) ≤
      (c:ℝ)*(19+4*(Nat.log 2 (2+d+2*W):ℝ)) +
        9*maskMean p n (fun xs=>(e xs:ℝ)) := by
  let L := (Nat.log 2 (2+d+2*W):ℝ)
  let C := (c:ℝ)*(15+4*L)
  have hsub : maskMean p n (fun xs=>exactPhase (T xs) quota script k ∅ M) ≤
      maskMean p n (fun xs=> C+ (9*(e xs:ℝ) + 4*(deficit p n xs:ℝ))) := by
    apply maskMean_mono p hp hp1 n
    intro xs hx
    obtain ⟨ht,hbad,hb,hS,hcount⟩ := hcert xs hx
    have hst := stopped_suffix_bound p hp d (S xs) c (e xs) n hd hp_d xs hx hS hcount
    have hB := cutoff_linear_charge (b xs) c d (e xs) (deficit p n xs) W hc (by omega)
    have h := clean_start_fixed_tape (T xs) (b xs) c k quota script M ht hc hq hclean hold
    have h'' : (badLeft (T xs) k:ℝ) ≤ (e xs:ℝ)+c := by exact_mod_cast hbad
    dsimp [C,L]
    linarith only [hB,h,h'']
  have he := expected_deficit p hp hp1 n
  have he' : (maskAvg p n (fun xs=>(deficit p n xs:ℚ)):ℝ)≤1 := by exact_mod_cast he
  have hM : maskMean p n (fun xs=>(deficit p n xs:ℝ)) ≤ 1 := by
    simpa only [← maskMean_cast, Rat.cast_natCast] using he'
  have hC : maskMean p n (fun xs=> C+ (9*(e xs:ℝ) + 4*(deficit p n xs:ℝ))) =
    C+9*maskMean p n (fun xs=>(e xs:ℝ))+4*maskMean p n (fun xs=>(deficit p n xs:ℝ)) := by
    rw [show (fun xs=>C+(9*(e xs:ℝ)+4*(deficit p n xs:ℝ))) =
      (fun xs=>1*C+1*(9*(e xs:ℝ)+4*(deficit p n xs:ℝ))) by funext; ring]
    rw [maskMean_linear,maskMean_constant,maskMean_linear]
    ring
  rw [hC] at hsub
  have hc' : (1:ℝ)≤c := by exact_mod_cast (show 1≤c by omega)
  dsimp [C,L] at hsub
  linarith only [hsub,hM,hc']

#print axioms mixed_phase_rate
end MixedPaging
