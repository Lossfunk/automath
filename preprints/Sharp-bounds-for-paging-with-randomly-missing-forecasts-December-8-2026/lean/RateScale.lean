import MarkingSemantics
import WorstTrace

open Finset
open scoped BigOperators
noncomputable section
namespace AutoMath.PassivePaging

lemma phase_from_trace_capped (p : ℝ) (hp : 0<p) (hp1 : p≤1) (k : ℕ)
    (F : Fallback) (D P : Finset ℕ) (xs : List ℕ) (hk : xs.toFinset.card≤k) :
    passivePhase F p (xs.toFinset\P).card k D (phaseScript P xs) ≤
       ((xs.toFinset\P).card:ℝ)*(5+4*Nat.log 2 k) := by
  let c := (xs.toFinset\P).card
  have h := phaseScript_clean P xs
  have he := phaseScript_total P xs
  change passivePhase F p c k D (phaseScript P xs) ≤ (c:ℝ)*(5+4*Nat.log 2 k)
  by_cases hc : c=0
  · have h' : nClean (phaseScript P xs)=0 := h.trans hc
    unfold passivePhase
    simp only [zero_clean_phase F _ _ _ h',avgmask_const,hc,Nat.cast_zero,zero_mul,le_refl]
  · have hO : nOld (phaseScript P xs)+c≤k := by dsimp [c]; omega
    apply (phase_capacity_bound p hp hp1 c k (Nat.pos_of_ne_zero hc) F D (phaseScript P xs) h hO).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh : weight c k≤Nat.log 2 k := by unfold weight; exact_mod_cast Nat.log_mono_right (Nat.div_le_self k c)
    linarith

theorem sharp_order_upper (p : ℝ) (hp : 0<p) (hp1 : p≤1) (ell k n : ℕ)
    (hpE : 1≤p*((2:ℕ)^ell:ℕ))
    (ph : ℕ → List ℕ) (cache : ℕ → Finset ℕ) (a : ℕ → ℕ)
    (F : ℕ → Fallback) (D : ℕ → Finset ℕ)
    (hcap : ∀ i≤n, (ph i).toFinset.card≤k)
    (hcomplete : ∀ i<n,(ph i).toFinset.card=k)
    (hr : ∀ i≤n,DemandRun k (cache i) (ph i) (cache (i+1)) (a i)) :
    (2*k:ℕ)+
      (∑ i ∈ range n, passivePhase (F i) p ((ph (i+1)).toFinset\(ph i).toFinset).card k
        (D i) (phaseScript (ph i).toFinset (ph (i+1)))) ≤
       (2*k:ℕ)+2*(13+4*((min (Nat.log 2 k) ell:ℕ):ℝ))*(∑ i ∈ range (n+1), (a i:ℝ)) := by
  let c := fun i => ((ph (i+1)).toFinset\(ph i).toFinset).card
  let C := fun i => passivePhase (F i) p (c i) k (D i) (phaseScript (ph i).toFinset (ph (i+1)))
  change (2*k:ℕ)+(∑ i ∈ range n,C i)≤_
  apply global_upper n k a c C _ (by positivity)
  · intro i hi
    exact adjacent_clean_charge (hr i hi.le) (hr (i+1) (by omega)) (hcomplete i hi) rfl
  · intro i hi
    have h1 := phase_from_trace p hp hp1 ell k hpE (F i) (D i) (ph i).toFinset (ph (i+1)) (hcap _ (by omega))
    have h2 := phase_from_trace_capped p hp hp1 k (F i) (D i) (ph i).toFinset (ph (i+1)) (hcap _ (by omega))
    by_cases he : Nat.log 2 k≤ell
    · rw [min_eq_left he]
      change C i≤(c i:ℝ)*(5+4*Nat.log 2 k) at h2
      have hn : 0≤(c i:ℝ) := by positivity
      nlinarith
    · rw [min_eq_right (not_lt.mp (fun h=>he h.le))]
      simpa only [C,c,mul_comm] using h1

theorem sharp_order_lower (p : ℝ) (hp : 0≤p) (ell k : ℕ) (hpE : p*((2:ℕ)^(ell-1):ℕ)≤1)
    (R : ℝ) (hR : 1≤R)
    (hlower : ∀ j : ℕ, 1≤j → (2:ℕ)^j≤k → p*(((2:ℕ)^j)^2:ℕ)≤1/4 → (j:ℝ)/12≤R) :
    ((1+min (Nat.log 2 k) ell:ℕ):ℝ)/29≤R := by
  let m := min (Nat.log 2 k) ell
  let j := (m-3)/2
  have hm : m+1≤2*j+5 := by dsimp [j]; omega
  have hmr : ((m+1:ℕ):ℝ)≤2*(j:ℝ)+5 := by exact_mod_cast hm
  have hRj : (j:ℝ)/12≤R := by
    by_cases hj : j=0
    · simp [hj]; linarith
    · have hjk : j≤Nat.log 2 k := by
        have hn := min_le_left (Nat.log 2 k) ell
        dsimp [j,m] at *
        omega
      have hn : k≠0 := by
        intro he
        subst k
        have hh : Nat.log 2 0=0 := Nat.log_zero_right 2
        rw [hh] at hjk
        omega
      have hpok : (2:ℕ)^j≤k := Nat.pow_le_of_le_log hn hjk
      have hx : 2*j+2≤ell-1 := by
        have hh := min_le_right (Nat.log 2 k) ell
        dsimp [j,m] at *
        omega
      have ha : 4*(((2:ℕ)^j)^2)≤(2:ℕ)^(ell-1) := by
        have hr : 4*(((2:ℕ)^j)^2)=(2:ℕ)^(2*j+2) := by
          rw [pow_add,mul_comm 2 j,pow_mul]
          ring
        rw [hr]
        exact Nat.pow_le_pow_right (by decide) hx
      have ha' : (4:ℝ)*((((2:ℕ)^j)^2:ℕ):ℝ)≤((2:ℕ)^(ell-1):ℕ) := by exact_mod_cast ha
      exact hlower j (by omega) hpok (by nlinarith [mul_le_mul_of_nonneg_left ha' hp])
  change ((1+m:ℕ):ℝ)/29≤R
  push_cast at hmr ⊢
  linarith

#print axioms sharp_order_upper
#print axioms sharp_order_lower
end AutoMath.PassivePaging
