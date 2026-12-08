import MixedRate

noncomputable section
namespace MixedPaging
open Finset
open AutoMath.PassivePaging

/-- Number of true flags in the prefix regarded as a set of sampled ranks. -/
def samp (xs : List Bool) (m : ℕ) : Finset ℕ :=
  (range m).filter (fun j => xs[j]?.getD false)

lemma countMask_eq_card (xs : List Bool) (m : ℕ) :
    countMask (xs.take m)= (samp xs m).card := by
  induction xs generalizing m with
  | nil => simp [countMask,samp]
  | cons x xs ih =>
    cases m with
    | zero => simp [countMask,samp]
    | succ m =>
      have hs : samp (x::xs) (m+1) =
          (if x then insert 0 ((samp xs m).image Nat.succ) else (samp xs m).image Nat.succ) := by
        ext z
        cases z <;> cases x <;>
          simp [samp,Finset.mem_image,Nat.succ_lt_succ_iff, List.getElem?_cons_succ, Nat.succ_inj']
      rw [hs, List.take_succ_cons,countMask,ih]
      have hi : ((samp xs m).image Nat.succ).card=(samp xs m).card :=
        card_image_of_injective _ Nat.succ_injective
      have hn : 0∉(samp xs m).image Nat.succ := by simp
      cases x <;> simp [hi,hn,Nat.add_comm]

structure Horizon (xs : List Bool) (c n W : ℕ) where
  tape : Tape
  valid : ∀ j<n, (tape.report (c+j)).isSome = xs[j]?.getD false
  absent : ∀ j<n, tape.report (c+j)=none → tape.bad (c+j)=false
  time : ℕ→ℤ
  ordered : ∀ i j, c≤i → i≤j → j<c+n → time j + ((j-i:ℕ):ℤ) ≤ time i
  ok : ∀ j<n, ∀ u, tape.report (c+j)=some u →
    tape.bad (c+j) = decide (time (c+j)-(W:ℤ) > u ∨ time (c+j)+(W:ℤ) < u)

def good {xs : List Bool} {c n W : ℕ} (A : Horizon xs c n W) (s : ℕ) : Finset ℕ :=
  (samp xs s).filter (fun j => !(A.tape.bad (c+j)))

def wrong {xs : List Bool} {c n W : ℕ} (A : Horizon xs c n W) : ℕ :=
  ((samp xs n).filter (fun j => A.tape.bad (c+j))).card

def satisfies {xs : List Bool} {c n W : ℕ} (A : Horizon xs c n W) (s : ℕ) : Prop :=
  c≤(good A s).card

instance {xs : List Bool} {c n W : ℕ} (A : Horizon xs c n W) (s : ℕ) :
    Decidable (satisfies A s) := inferInstanceAs (Decidable (c≤(good A s).card))

def suffix {xs : List Bool} {c n W : ℕ} (A : Horizon xs c n W) : ℕ :=
  by
    classical
    exact if h : ∃ s, satisfies A s then min n (Nat.find h) else n

lemma suffix_le {xs : List Bool} {c n W : ℕ} (A : Horizon xs c n W) :
    suffix A≤n := by unfold suffix; split <;> omega

lemma suffix_short_prefix {xs : List Bool} {c n W : ℕ} (A : Horizon xs c n W) :
    suffix A=0 ∨ (good A (suffix A-1)).card<c := by
  by_cases he : suffix A=0
  · exact Or.inl he
  right
  classical
  by_cases hz : ∃ s, satisfies A s
  · have ht : suffix A=min n (Nat.find hz) := by simp [suffix,hz]
    have hj : min n (Nat.find hz)-1 < Nat.find hz := by
      rw [ht] at he
      have hm := min_le_right n (Nat.find hz)
      omega
    rw [ht]
    exact Nat.lt_of_not_ge (Nat.find_min hz hj)
  · have ht : suffix A=n := by simp [suffix,hz]
    rw [ht]
    exact Nat.lt_of_not_ge (fun h => hz ⟨n-1,h⟩)

lemma prefix_errors_le {xs : List Bool} {c n W : ℕ} (A : Horizon xs c n W) (m : ℕ) (hm : m≤n) :
    countMask (xs.take m)≤(good A m).card+wrong A := by
  rw [countMask_eq_card]
  have hs : samp xs m ⊆ samp xs n := by
    intro i hi
    obtain ⟨hi,hj⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hi).trans_le hm),hj⟩
  have hsplit := filter_card_add_filter_neg_card_eq_card
    (s:=samp xs m) (p:=fun j=>A.tape.bad (c+j)=true)
  have hneg : {a ∈ samp xs m | ¬ A.tape.bad (c+a)=true}=good A m := by
    ext a; simp [good]
  rw [hneg] at hsplit
  have hw := card_le_card (show ((samp xs m).filter (fun j=>A.tape.bad (c+j))) ⊆
      (samp xs n).filter (fun j=>A.tape.bad (c+j)) from
      fun j h => mem_filter.mpr ⟨hs (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
  change _≤wrong A at hw
  omega

lemma suffix_stops {xs : List Bool} {c n W : ℕ} (A : Horizon xs c n W) :
    suffix A=0 ∨ countMask (xs.take (suffix A-1))<c+wrong A := by
  rcases suffix_short_prefix A with h|h
  · exact Or.inl h
  exact Or.inr ((prefix_errors_le A _ (by have := suffix_le A; omega)).trans_lt (by omega))


theorem wrong_covers {xs : List Bool} {c n W : ℕ} (A : Horizon xs c n W) :
    badLeft A.tape (c+n) ≤ wrong A+c := by
  let E := (samp xs n).filter (fun j => A.tape.bad (c+j))
  have hsub : ((range (c+n)).filter (fun q => A.tape.bad q)) ⊆
    range c ∪ E.image (fun j => c+j) := by
    intro q hq
    obtain ⟨hqr,hbad⟩ := mem_filter.mp hq
    have ha := mem_range.mp hqr
    by_cases h : q<c
    · exact mem_union_left _ (mem_range.mpr h)
    · let j := q-c
      have hqj : c+j=q := by dsimp [j]; omega
      have hj : j<n := by dsimp [j]; omega
      have hp : (A.tape.report (c+j)).isSome = true := by
        cases he : A.tape.report (c+j) with
        | some u => rfl
        | none =>
          have hf := A.absent j hj he
          rw [hqj,hbad] at hf
          contradiction
      have hm : xs[j]?.getD false = true := (A.valid j hj).symm.trans hp
      apply mem_union_right
      apply mem_image.mpr
      exact ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hj,hm⟩,by rwa [hqj]⟩,hqj⟩
  have h := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_range,card_image_of_injective _ (by intro i j hi; dsimp at hi; omega)] at h
  exact h.trans_eq (by simp [E,wrong,add_comm])

def cutoff {xs : List Bool} {c n W : ℕ} (A : Horizon xs c n W) : ℕ :=
  min (c+n) (c+suffix A+2*W)

lemma suffix_ok {xs : List Bool} {c n W : ℕ} (A : Horizon xs c n W)
    (hn : suffix A<n) : satisfies A (suffix A) := by
  classical
  by_cases hh : ∃ s, satisfies A s
  · have he : suffix A=min n (Nat.find hh) := by simp [suffix,hh]
    rw [he] at hn ⊢
    have hi : Nat.find hh<n := by omega
    simpa [min_eq_right hi.le] using Nat.find_spec hh
  · have he : suffix A=n := by simp [suffix,hh]
    omega

theorem cutoff_valid {xs : List Bool} {c n W : ℕ} (A : Horizon xs c n W) (hc : 0<c) :
    validTape A.tape (cutoff A) c (c+n) := by
  unfold cutoff
  by_cases hh : c+n≤c+suffix A+2*W
  · simpa [min_eq_left hh] using validTape_of_trivial A.tape (c+n) c
  have hh' : c+suffix A+2*W≤c+n := by omega
  rw [min_eq_right hh']
  have hs : suffix A<n := by omega
  have hg := suffix_ok A hs
  have hS : 0<suffix A := by
    by_contra! h0
    have he : suffix A=0 := by omega
    unfold satisfies at hg
    rw [he] at hg
    simp [good,samp] at hg
    omega
  let j := c+suffix A-1
  let G := (good A (suffix A)).image (fun q => c+q)
  have hv : c≤G.card := by
    dsimp [G]
    rwa [card_image_of_injective _ (by intro i k h; dsimp at h; omega)]
  have hGj : ∀ i ∈ G, c≤i ∧ i≤j := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    have hu' := mem_range.mp (mem_filter.mp (mem_filter.mp hu).1).1
    dsimp [j]
    omega
  apply validTape_of_suffix A.tape _ c (c+n) G (A.time j-W) hv
  · intro i hi
    have h := (hGj i hi).2
    apply mem_range.mpr
    dsimp [j] at h
    omega
  · intro i hi
    obtain ⟨u,hu,hu_eq⟩ := mem_image.mp hi
    obtain ⟨hus,hub⟩ := mem_filter.mp hu
    obtain ⟨hu',hum⟩ := mem_filter.mp hus
    have hUn := (mem_range.mp hu').trans hs
    have hIs : (A.tape.report i).isSome = true := by rw [← hu_eq,A.valid u hUn]; exact hum
    cases he : A.tape.report i with
    | none => simp [he] at hIs
    | some t =>
      refine ⟨t,rfl,?_⟩
      have hcj : j<c+n := by dsimp [j]; omega
      have ho := A.ordered i j (hGj i hi).1 (hGj i hi).2 hcj
      have hq := A.ok u hUn t (by rwa [hu_eq])
      rw [hu_eq] at hq
      rw [hu_eq] at hub
      have hpass : ¬(A.time i - (W:ℤ)>t ∨ A.time i +(W:ℤ)<t) := by
        intro h
        rw [decide_eq_true h] at hq
        simp [hq] at hub
      omega
  · intro q hq hqk t ht hL
    have hU : q-c<n := by omega
    have he : c+(q-c)=q := by omega
    have ho := A.ordered j q (by dsimp [j]; omega) (by dsimp [j]; omega) hqk
    have hqq := A.ok (q-c) hU t (by rwa [he])
    rw [he,decide_eq_true (Or.inr (by dsimp [j] at *; omega))] at hqq
    exact hqq

/-- Actual tolerant policy on a full first-use phase, with no
per-tape cutoff or error-budget premise. A forecast may depend on the
entire availability tape; all transition coins stay independent. -/
theorem tolerant_horizon (p : ℚ) (hp : 0≤p) (hp1 : p≤1) (d c n quota W : ℕ)
    (hd : 0<d) (hp_d : 2≤(d:ℚ)*p) (hc : 0<c) (hq : weight c (c+n)≤(quota:ℝ))
    (script : List Step) (hclean : nClean script=c) (hold : nOld script≤n)
    (A : ∀ xs : List Bool, Horizon xs c n W) (M : ℕ→Mode) :
    maskMean p n (fun xs=>exactPhase (A xs).tape quota script (c+n) ∅ M) ≤
      (c:ℝ)*(19+4*(Nat.log 2 (2+d+2*W):ℝ)) +
        9*maskMean p n (fun xs=>(wrong (A xs):ℝ)) := by
  apply mixed_phase_rate p hp hp1 d c (c+n) quota W n hd hp_d hc hq script hclean (by omega)
    (fun xs=>(A xs).tape) (fun xs=>cutoff (A xs))
    (fun xs=>suffix (A xs)) (fun xs=>wrong (A xs)) M
  intro xs _
  exact ⟨cutoff_valid (A xs) hc, wrong_covers (A xs), min_le_right _ _,
    suffix_le (A xs), suffix_stops (A xs)⟩

#print axioms tolerant_horizon
#print axioms cutoff_valid
#print axioms wrong_covers
#print axioms suffix_stops
end MixedPaging
