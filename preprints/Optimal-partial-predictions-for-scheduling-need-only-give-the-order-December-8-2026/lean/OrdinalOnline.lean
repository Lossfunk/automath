import OrdinalExact

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer.Ordinal
open RankTransfer RankTransfer.Optimal

theorem cut_is_prior (rr : Bool) (i : ℕ) (h : rr = false ∨ 0 < i) :
    i+1 < rawCut rr i := by
  match i with
  | 0 => rcases h with h|h
         · subst rr; decide
         · omega
  | 1 => cases rr <;> decide
  | 2 => cases rr <;> decide
  | i+3 =>
    change i+4 < sNat (i+3)
    rw [sNat_eq]
    unfold shift
    have hiN : 3 ≤ i + 3 := by omega
    have hi : (3:ℝ) ≤ ((i+3:ℕ):ℝ) := by exact_mod_cast hiN
    have hm := mul_nonneg (show 0≤k-1 by linarith [k_lo]) (sub_nonneg.mpr hi)
    have hn : ((i+4:ℕ):ℝ)≤k*((i+3:ℕ):ℝ) := by push_cast at *; nlinarith [k_lo]
    have hh := Nat.le_floor hn
    omega

lemma sNat_mono : Monotone sNat := by
  intro i j hij
  rw [sNat_eq,sNat_eq]
  unfold shift
  gcongr
  exact k_nonneg

theorem cut_mono (rr : Bool) : Monotone (rawCut rr) := by
  apply monotone_nat_of_le_succ
  intro i
  match i with
  | 0 => cases rr <;> decide
  | 1 => cases rr <;> decide
  | 2 => cases rr <;> decide
  | i+3 => exact sNat_mono (by omega)

-- Lockstep following catch-up: by the finishing time of the known job a,
-- a still-present unknown has attained a (or has already finished sooner).
-- At an unknown job's completion the final known job has attained zero if
-- b ≤ p (before the final phase), otherwise min a b.
def finalKnownDelay (a b : ℝ) := min a b
def finalUnknownDelay (a b p : ℝ) := if b≤p then 0 else min a b
def blockKnownDelay (b z : ℝ) := min z b
def blockUnknownDelay (a b z : ℝ) := if z<b then a else 0

theorem rr_clock_pair {a b p : ℝ} (h : p≤a) :
    finalKnownDelay a b + finalUnknownDelay a b p = finalRR a b p := by
  unfold finalKnownDelay finalUnknownDelay finalRR
  by_cases hb : b≤p
  · simp [hb,min_eq_right (hb.trans h)]
  · simp only [hb,if_false]
    ring

def knownDelay (B : ℕ) (rr : Bool) (i : ℕ) (a : ℕ → ℝ) (b : ℝ) : ℝ :=
  if rr=true ∧ i=0 then finalKnownDelay (a 1) b
  else blockKnownDelay b (a (capped (B+1) rr i))

def unknownDelay (B : ℕ) (rr : Bool) (i : ℕ) (a : ℕ → ℝ) (b : ℝ) : ℝ :=
  if rr=true ∧ i=0 then finalUnknownDelay (a 1) b (a 3)
  else blockUnknownDelay (a (i+1)) b (a (capped (B+1) rr i))

theorem clock_pair (B : ℕ) (rr : Bool) (i : ℕ) (a : ℕ → ℝ) (b : ℝ) (h : a 3≤a 1) :
    knownDelay B rr i a b + unknownDelay B rr i a b = ordCost B rr i a b := by
  unfold knownDelay unknownDelay ordCost
  split_ifs with hi
  · exact rr_clock_pair h
  · unfold blockKnownDelay blockUnknownDelay mixed
    ring

variable {α : Type} [LinearOrder α]

def rankCompletion (s I : Finset α) (x : α → ℝ) (rr : Bool) : ℝ :=
      (∑ i ∈ range I.card,
        ((∑ u ∈ range I.card, if i≤u then listSizes I x (u+1) else 0) +
           ∑ j ∈ s\I, knownDelay I.card rr i (listSizes I x) (x j))) +
      ∑ j ∈ s\I, ((∑ t ∈ s\I,min (x t) (x j)) +
                ∑ i ∈ range I.card, unknownDelay I.card rr i (listSizes I x) (x j))

theorem completion_result {s I : Finset α} (hsub : I⊆s)
    (hB : 3≤I.card) (x : α → ℝ) (hx : ∀ i ∈ s, 0≤x i) (ha : Antitone x) :
    (3*rankCompletion s I x true+13*rankCompletion s I x false)/16 = ordinalCost s I x := by
  let p := fun i j => min (x i) (x j)
  have hpair : ∀ rr : Bool, rankCompletion s I x rr =
      singletonTotal s x + (1/2)*orderedTotal I p +
       orderedTotal (s\I) p + ∑ j ∈ s\I, branchMixed I x rr j := by
    intro rr
    let a := listSizes I x
    have hIZ : ∀ i∈I, 0≤x i := fun i hi => hx i (hsub hi)
    have hv : a 3≤a 1 := sizes_desc rfl x hIZ ha (by omega) (by omega) (by omega)
    have hknown0 : (∑ i ∈ range I.card, ∑ u ∈ range I.card,
      if i≤u then a (u+1) else 0) =
      singletonTotal I x + (1/2)*orderedTotal I p := by
      have hsum : (∑ i ∈ range I.card, ∑ u ∈ range I.card, if i≤u then a (u+1) else 0) =
           ∑ u ∈ range I.card, ((u:ℝ)+1)*a (u+1) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro u hu
        have hu' := mem_range.mp hu
        rw [←sum_filter]
        have hF : (range I.card).filter (fun i => i≤u)=range (u+1) := by
          ext i
          simp only [mem_filter,mem_range]
          omega
        rw [hF]
        simp [nsmul_eq_mul,Nat.cast_add]
      rw [hsum, ←diagonal_realize rfl, ←ordered_realize rfl x hIZ ha]
      unfold diagonalMass orderedMass
      simp only [mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro u hu
      ring
    have hunk : (∑ j ∈ s\I, ∑ t ∈ s\I, min (x t) (x j)) =
        singletonTotal (s\I) x + orderedTotal (s\I) p := by
      unfold singletonTotal orderedTotal
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      rw [←sum_erase_add (s\I) (fun t => min (x t) (x j)) hj,min_self,add_comm]
      apply congrArg ((x j)+·)
      apply sum_congr rfl
      intro i hi
      exact min_comm _ _
    have hs : singletonTotal I x + singletonTotal (s\I) x = singletonTotal s x := by
      unfold singletonTotal
      rw [add_comm]
      exact sum_sdiff hsub
    have hm : (∑ i ∈ range I.card, ∑ j ∈ s\I, knownDelay I.card rr i a (x j)) +
         (∑ j ∈ s\I, ∑ i ∈ range I.card, unknownDelay I.card rr i a (x j)) =
         ∑ j ∈ s\I, branchMixed I x rr j := by
      rw [sum_comm,←sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      unfold branchMixed
      rw [←sum_add_distrib]
      exact sum_congr rfl (fun i _ => clock_pair _ _ _ _ _ hv)
    unfold rankCompletion
    change (∑ i ∈ range I.card,
      ((∑ u ∈ range I.card, if i≤u then a (u+1) else 0) +
      ∑ j ∈ s\I, knownDelay I.card rr i a (x j))) +
      ∑ j ∈ s\I, ((∑ t ∈ s\I,min (x t) (x j)) +
      ∑ i ∈ range I.card, unknownDelay I.card rr i a (x j)) = _
    simp only [sum_add_distrib]
    rw [hknown0,hunk]
    linarith
  rw [hpair true,hpair false]
  unfold ordinalCost ordMixed
  simp only [div_eq_mul_inv,←sum_mul,sum_add_distrib,←mul_sum]
  ring

theorem ordinal_clock_expected {s : Finset α} {n B : ℕ} (hs : s.card=n+2)
    (hB : B≤n) (hThree : 3≤B+1) (x : α → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (ha : Antitone x) :
    (∑ I ∈ s.powersetCard (B+1),
       (3*rankCompletion s I x true+13*rankCompletion s I x false)/16) /
       ((n+2).choose (B+1):ℝ) ≤
      sharpTarget ((n+2:ℕ):ℝ) ((B+1:ℕ):ℝ) *
      (singletonTotal s x + (1/2)*orderedTotal s (fun i j => min (x i) (x j))) := by
  have hsum : (∑ I ∈ s.powersetCard (B+1),
      (3*rankCompletion s I x true+13*rankCompletion s I x false)/16) =
       ∑ I ∈ s.powersetCard (B+1), ordinalCost s I x := by
    apply sum_congr rfl
    intro I hI
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hI
    exact completion_result hsub (by omega) x hx ha
  rw [hsum]
  exact ordinal_sharp_expected hs hB hThree x hx ha

#print axioms ordinal_clock_expected
#print axioms cut_is_prior
#print axioms cut_mono
#print axioms completion_result
end RankTransfer.Ordinal
