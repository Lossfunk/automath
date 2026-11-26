import StateCount

open scoped BigOperators
namespace CanonicalSketch
variable {K S : Type*} [Fintype K] [LinearOrder K]

def rankLE (x : Hist K) (v : K) : ℕ := ∑ i, if i≤v then x i else 0
def before (x : Hist K) (v : K) : ℕ := ∑ i, if i<v then x i else 0

def MedianAnswer (eps : ℝ) (x : Hist K) (v : K) : Prop :=
  (before x v : ℝ) ≤ (1/2+eps)*mass x ∧ (1/2-eps)*mass x ≤ rankLE x v

lemma rankLE_le_mass (x : Hist K) (v : K) : rankLE x v ≤ mass x := by
  apply Finset.sum_le_sum
  intro i _
  split <;> simp

lemma prefix_mono (x : Hist K) {a b : K} (h : a≤b) : rankLE x a ≤ rankLE x b := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hi:i≤a
  · simp [hi,hi.trans h]
  · simp [hi]

lemma prefix_le_before (x : Hist K) {a b : K} (h : a<b) : rankLE x a ≤ before x b := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hi:i≤a
  · simp [hi,hi.trans_lt h]
  · simp [hi]

def atomNat (i : K) (n : ℕ) : Hist K := fun j=>if j=i then n else 0

lemma mass_atomNat (i : K) (n : ℕ) : mass (atomNat i n)=n := by
  simp [mass,atomNat]
lemma prefix_atomNat (i v : K) (n : ℕ) : rankLE (atomNat i n) v=if i≤v then n else 0 := by
  unfold rankLE atomNat
  have h (j : K) : (if j≤v then (if j=i then n else 0) else 0) =
        if j=i then (if i≤v then n else 0) else 0 := by
    by_cases e:j=i <;> simp [e]
  simp_rw [h]
  simp
lemma prefix_add (x z : Hist K) (v : K) : rankLE (x+z) v=rankLE x v+rankLE z v := by
  unfold rankLE
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h:i≤v <;> simp [h]
lemma mass_add (x z : Hist K) : mass (x+z)=mass x+mass z := by
  unfold mass
  simp [Finset.sum_add_distrib]

lemma median_prefix_collision (G : Hist K→S) (hs : Congruent G)
    (d : ℕ→S→K) (eps : ℝ) (he : 0≤eps)
    (ha : ∀ x, MedianAnswer eps x (d (mass x) (G x)))
    (x y : Hist K) (hxy : G x=G y) (hm : mass x=mass y) (v : K) :
    |(rankLE x v:ℝ)-rankLE y v| ≤ 4*eps*mass x := by
  have hb (a b : Hist K) (hab : G a=G b) (hmb : mass a=mass b) :
      (rankLE a v:ℝ)-(rankLE b v:ℝ) ≤ 4*eps*mass a := by
    by_contra! hgap
    have hltR : (rankLE b v:ℝ)<rankLE a v := by
      have h0 : 0≤4*eps*mass a := by positivity
      linarith
    have hlt : rankLE b v < rankLE a v := by exact_mod_cast hltR
    have hex : ∃ i, v < i := by
      by_contra! h
      have ha' : rankLE a v=mass a := by simp [rankLE,mass,h]
      have hb' : rankLE b v=mass b := by simp [rankLE,mass,h]
      omega
    obtain ⟨i,hi⟩ := hex
    let n := mass a
    let pa := rankLE a v
    let pb := rankLE b v
    let H := pa+pb-n
    let L := n-(pa+pb)
    let z := atomNat i H + atomNat v L
    have hh : n+H=pa+pb+L := by dsimp [H,L]; omega
    have hHL : H+L≤n := by
      have e1 : pa≤n := rankLE_le_mass _ _
      have e2 : pb≤n := (rankLE_le_mass _ _).trans_eq hmb.symm
      dsimp [H,L]; omega
    have haMass : mass (a+z)=n+H+L := by simp [z,n,mass_add,mass_atomNat,add_assoc]
    have hbMass : mass (b+z)=n+H+L := by
      simp [z,n,mass_add,mass_atomNat,hmb,add_assoc]
    have hap : rankLE (a+z) v=pa+L := by simp [z,pa,prefix_add,prefix_atomNat,not_le_of_gt hi]
    have hbp : rankLE (b+z) v=pb+L := by simp [z,pb,prefix_add,prefix_atomNat,not_le_of_gt hi]
    have hd : d (mass (a+z)) (G (a+z))=d (mass (b+z)) (G (b+z)) := by
      rw [haMass,hbMass,hs a b hab z]
    let t := d (mass (a+z)) (G (a+z))
    have qa : MedianAnswer eps (a+z) t := ha _
    have qb : MedianAnswer eps (b+z) t := by
      dsimp [t]; rw [hd]; exact ha _
    have hdelta : 2*eps*(n+H+L:ℝ) < (pa:ℝ)-pb := by
      have hHL' : (H:ℝ)+L≤n := by exact_mod_cast hHL
      have hgap' : 4*eps*n < (pa:ℝ)-pb := hgap
      nlinarith [mul_nonneg he (sub_nonneg.mpr hHL')]
    have htally : (n:ℝ)+H=pa+pb+L := by exact_mod_cast hh
    by_cases htv : t≤v
    · have hupper := prefix_mono (b+z) htv
      rw [hbp] at hupper
      have hupper' : (rankLE (b+z) t:ℝ) ≤ (pb:ℝ)+L := by exact_mod_cast hupper
      have hq := qb.2
      rw [hbMass] at hq
      push_cast at hq
      nlinarith
    · have hlower := prefix_le_before (a+z) (lt_of_not_ge htv)
      rw [hap] at hlower
      have hlower' : (pa:ℝ)+L ≤ (before (a+z) t:ℝ) := by exact_mod_cast hlower
      have hq := qa.1
      rw [haMass] at hq
      push_cast at hq
      nlinarith
  apply abs_le.mpr
  constructor
  · have h := hb y x hxy.symm hm.symm
    rw [←hm] at h
    linarith
  · exact hb x y hxy hm

#print axioms median_prefix_collision
end CanonicalSketch

namespace CanonicalSketch
variable {K S : Type*} [Fintype K] [LinearOrder K]

def fiberRanks (G : Hist K→S) (v : K) (n : ℕ) (u : S) : Set ℝ :=
  {a | ∃ x : Hist K, mass x=n ∧ G x=u ∧ a=(rankLE x v:ℝ)}

noncomputable def medianInducedRank (G : Hist K→S) (v : K) (n : ℕ) (u : S) : ℝ :=
  (sInf (fiberRanks G v n u) + sSup (fiberRanks G v n u))/2

lemma rank_eval (x : Hist K) (v : K) :
    evalHist (fun i => if i≤v then 1 else 0) x = (rankLE x v:ℝ) := by
  unfold evalHist rankLE
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  by_cases h:i≤v <;> simp [h]

lemma induced_rank_accurate (G : Hist K→S) (hs : Congruent G)
    (d : ℕ→S→K) (eps : ℝ) (he : 0≤eps)
    (ha : ∀ x, MedianAnswer eps x (d (mass x) (G x))) (v : K) (x : Hist K) :
    |evalHist (fun i=>if i≤v then 1 else 0) x-medianInducedRank G v (mass x) (G x)| ≤
      (2*eps)*mass x := by
  let A := fiberRanks G v (mass x) (G x)
  let a : ℝ := rankLE x v
  have hax : a∈A := ⟨x,rfl,rfl,rfl⟩
  have hne : A.Nonempty := ⟨a,hax⟩
  have hlo : BddBelow A := by
    refine ⟨0,?_⟩
    rintro _ ⟨y,hy,hG,rfl⟩
    positivity
  have hhi : BddAbove A := by
    refine ⟨mass x,?_⟩
    rintro _ ⟨y,hy,hG,rfl⟩
    rw [← hy]
    exact_mod_cast rankLE_le_mass y v
  have hdiam : sSup A ≤ sInf A + 4*eps*mass x := by
    apply csSup_le hne
    intro q hq
    have hq' : q - 4*eps*mass x ≤ sInf A := by
      apply le_csInf hne
      rintro w ⟨y,hy,hG,rfl⟩
      obtain ⟨z,hz,hGz,rfl⟩ := hq
      have c := median_prefix_collision G hs d eps he ha z y (hGz.trans hG.symm) (hz.trans hy.symm) v
      rw [hz] at c
      linarith [le_abs_self ((rankLE z v:ℝ)-rankLE y v)]
    linarith
  have hmin := csInf_le hlo hax
  have hmax := le_csSup hhi hax
  rw [rank_eval]
  change |a-(sInf A+sSup A)/2| ≤ _
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem median_forces_rank_growth (G : Hist K→S) (hs : Congruent G)
    (d : ℕ→S→K) (eps : ℝ) (he : 0≤eps)
    (ha : ∀ x, MedianAnswer eps x (d (mass x) (G x))) :
    ∃ r : ℕ, (∃ A : K→K→ℝ, (∀ j i, |(if i≤j then 1 else 0)-A j i|≤2*eps) ∧
       Module.finrank ℝ (LinearMap.range (matrixLin A)) ≤ r) ∧
    ∀ (n m : ℕ), ({s : S // ∃ x : Hist K, mass x=n ∧ G x=s} ↪ Fin m) →
      (r+n-1).choose n ≤ m := by
  exact canonical_numeric_bound_public_length G hs (fun j i=>if i≤j then 1 else 0)
    (medianInducedRank G) (2*eps) (by positivity) (induced_rank_accurate G hs d eps he ha)

#print axioms median_forces_rank_growth
end CanonicalSketch
