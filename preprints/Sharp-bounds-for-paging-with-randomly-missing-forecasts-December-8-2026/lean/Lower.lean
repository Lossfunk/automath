import Erasure
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators
noncomputable section
namespace AutoMath.PassivePaging

-- Prefix-dependent state. Every step is an independent uniform draw from U.
-- Fewer than all unseen core pages fit after a free sweep of pinned pages.
def stepBill (sweep : List ℕ → ℕ) (cache : List ℕ → Finset ℕ) (pre0 : List ℕ) (q : ℕ) : ℝ :=
  (sweep pre0:ℝ)+(if q∈cache pre0 then 0 else 1)

def revealCost (sweep : List ℕ → ℕ) (cache : List ℕ → Finset ℕ) :
    ℕ → Finset ℕ → List ℕ → ℝ
  | 0,_,_ => 0
  | n+1,U,pre =>
    av U (fun q => stepBill sweep cache pre q + revealCost sweep cache n (U.erase q) (q::pre))

def harmonicRest : ℕ → ℝ
  | 0 => 0
  | n+1 => harmonicRest n+1/((n+2:ℕ):ℝ)

lemma sweep_missing {U pinned cache : Finset ℕ} {k : ℕ}
    (hcap : cache.card≤k) (hpin : pinned⊆cache) (hdis : Disjoint pinned U)
    (htot : k<U.card+pinned.card) : ∃ q∈U,q∉cache := by
  by_contra! hh
  have hsub : pinned∪U⊆cache := union_subset hpin hh
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdis] at hcard
  omega

lemma bill_uniform (sweep : List ℕ → ℕ) (cache : List ℕ → Finset ℕ) (pre : List ℕ)
    (U : Finset ℕ) (hU : 0<U.card)
    (hmiss : sweep pre=0 → ∃ q∈U,q∉cache pre) :
    1/(U.card:ℝ) ≤ av U (stepBill sweep cache pre) := by
  have hu : (0:ℝ)<U.card := by exact_mod_cast hU
  apply (div_le_div_iff_of_pos_right hu).mpr
  by_cases hh : sweep pre=0
  · obtain ⟨q,hq,hqc⟩ := hmiss hh
    have h := single_le_sum (f := stepBill sweep cache pre)
      (fun j _ => by unfold stepBill; split_ifs <;> positivity) hq
    simpa [stepBill,hh,hqc] using h
  · have hp : 1≤sweep pre := by omega
    obtain ⟨q,hq⟩ := card_pos.mp hU
    have h := single_le_sum (f := stepBill sweep cache pre)
      (fun j _ => by unfold stepBill; split_ifs <;> positivity) hq
    have he : 1≤stepBill sweep cache pre q := by
      unfold stepBill
      have hp' : (1:ℝ)≤sweep pre := by exact_mod_cast hp
      split_ifs <;> linarith
    exact he.trans h

-- `ok` is the no-lookahead continuation's invariant, maintained under every
-- possible revelation (so the conclusion also holds after conditioning on history).
theorem reveal_lower (sweep : List ℕ → ℕ) (cache : List ℕ → Finset ℕ)
    (ok : Finset ℕ → List ℕ → Prop)
    (hnext : ∀ U pre, ok U pre → ∀ q∈U, ok (U.erase q) (q::pre))
    (hmiss : ∀ U pre, ok U pre → 1<U.card → sweep pre=0 → ∃ q∈U,q∉cache pre)
    (n : ℕ) (U : Finset ℕ) (pre : List ℕ) (hsize : U.card=n+1) (h : ok U pre) :
    harmonicRest n≤revealCost sweep cache n U pre := by
  induction n generalizing U pre with
  | zero => simp [harmonicRest,revealCost]
  | succ n ih =>
    rw [harmonicRest,revealCost,av_add]
    have hUp : 0<U.card := by omega
    have hbill := bill_uniform sweep cache pre U hUp (hmiss U pre h (by omega))
    have hfuture :
        harmonicRest n ≤ av U (fun q=>revealCost sweep cache n (U.erase q) (q::pre)) := by
      rw [←av_const U hUp (harmonicRest n)]
      apply av_mono
      intro q hq
      apply ih _ _ _ (hnext U pre h q hq)
      rw [card_erase_of_mem hq]
      omega
    rw [←show U.card=n+2 by omega]
    linarith

lemma epoch_shape (L : ℕ) (hL : 2≤L) :
    (L+1)+L+L*(L+1)/2≤2*L^2 := by
  have h1 : (L*(L+1)/2)*2≤L*(L+1) := Nat.div_mul_le_self _ _
  have h2 : 0≤(L-2)*(3*L+1) := Nat.zero_le _
  have h3 : 2≤L := hL
  have hh : L*(L+1)=L^2+L := by ring
  have ht : L^2+L+2*((L+1)+L)≤4*L^2 := by
    zify at h3 ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) (show (0:ℤ)≤3*L+1 by positivity)]
  omega

theorem no_hint_mass (p : ℝ) (m d : ℕ) :
    avgMask p m d (fun S=>if S=∅ then (1:ℝ) else 0) = (1-p)^m := by
  induction m generalizing d with
  | zero => simp [avgMask]
  | succ m ih =>
    rw [avgMask]
    have he : (fun S : Finset ℕ => if insert d S=∅ then (1:ℝ) else 0) = fun _=>0 := by
      funext S
      simp
    rw [he,avgmask_const,ih,pow_succ]
    ring

lemma bernoulli_bound (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (m : ℕ) :
    1-(m:ℝ)*p≤(1-p)^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]
    have hh := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hp1)
    have he : 0≤(m:ℝ)*p*p := by positivity
    push_cast
    nlinarith

theorem erased_epoch_mass (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (L : ℕ) (hL : 2≤L)
    (hsmall : p*((L^2:ℕ):ℝ)≤1/4) (d : ℕ) :
    (1:ℝ)/2 ≤ avgMask p ((L+1)+L+L*(L+1)/2) d (fun S=>if S=∅ then 1 else 0) := by
  rw [no_hint_mass]
  have h := bernoulli_bound p hp hp1 ((L+1)+L+L*(L+1)/2)
  have hN : (((L+1)+L+L*(L+1)/2:ℕ):ℝ)≤2*((L^2:ℕ):ℝ) := by exact_mod_cast epoch_shape L hL
  have ht := mul_le_mul_of_nonneg_right hN hp
  nlinarith

lemma harmonic_nonneg (n : ℕ) : 0≤harmonicRest n := by
  induction n with
  | zero => simp [harmonicRest]
  | succ n ih => simp only [harmonicRest]; positivity

theorem epoch_harmonic_lower (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (L : ℕ) (hL : 2≤L)
    (hsmall : p*((L^2:ℕ):ℝ)≤1/4) (d : ℕ)
    (sweep : List ℕ → ℕ) (cache : List ℕ → Finset ℕ) (U : Finset ℕ) (pre : List ℕ)
    (ok : Finset ℕ → List ℕ → Prop)
    (hnext : ∀ U pre, ok U pre → ∀ q∈U, ok (U.erase q) (q::pre))
    (hmiss : ∀ U pre, ok U pre → 1<U.card → sweep pre=0 → ∃ q∈U,q∉cache pre)
    (hsize : U.card=L+1) (hinit : ok U pre)
    (fullCost : Finset ℕ → ℝ) (hcost : ∀ S,0≤fullCost S)
    (hErased : revealCost sweep cache L U pre≤fullCost ∅) :
    (1/2:ℝ)*harmonicRest L ≤ avgMask p ((L+1)+L+L*(L+1)/2) d fullCost := by
  have hL0 := reveal_lower sweep cache ok hnext hmiss L U pre hsize hinit
  have hn := harmonic_nonneg L
  let f := fun S : Finset ℕ => (harmonicRest L)*(if S=∅ then 1 else 0)
  have hb := avgmask_mono p hp hp1 ((L+1)+L+L*(L+1)/2) d f fullCost (fun S _ => by
    by_cases hs : S=∅
    · subst S
      simpa [f] using hL0.trans hErased
    · simpa [f,hs] using hcost S)
  unfold f at hb
  rw [avgmask_mul] at hb
  have he := mul_le_mul_of_nonneg_left (erased_epoch_mass p hp hp1 L hL hsmall d) hn
  linarith

#print axioms reveal_lower
#print axioms epoch_harmonic_lower
end AutoMath.PassivePaging
