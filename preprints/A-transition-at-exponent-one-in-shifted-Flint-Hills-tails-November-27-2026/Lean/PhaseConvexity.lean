import PhaseAllClassification
open scoped Topology BigOperators
namespace FlintHills

theorem rpow_merge_strict_convex {a b p : ℝ} (ha : 0<a) (hb : 0<b) (hp : 1<p) :
    a^p+b^p < (a+b)^p := by
  have hZ := add_pos ha hb
  have h1 : a/(a+b)<1 := (div_lt_one hZ).mpr (by linarith)
  have h2 : b/(a+b)<1 := (div_lt_one hZ).mpr (by linarith)
  have ht (x : ℝ) (hx : 0<x) (hX : x<1) : x^p<x := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hx hX hp
  have h := add_lt_add (ht _ (div_pos ha hZ) h1) (ht _ (div_pos hb hZ) h2)
  rw [Real.div_rpow ha.le hZ.le,Real.div_rpow hb.le hZ.le,← add_div,← add_div,div_self hZ.ne'] at h
  simpa using (div_lt_iff₀ (Real.rpow_pos_of_pos hZ p)).mp h

theorem rpow_superadd_sum {κ : Type*} (s : Finset κ) (f : κ→ℝ)
    (hf : ∀ i∈s,0≤f i) {p : ℝ} (hp : 1≤p) :
    (∑ i∈s,(f i)^p) ≤ (∑ i∈s,f i)^p := by
  classical
  have hp0 : 0<p := lt_of_lt_of_le zero_lt_one hp
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne']
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self _ _)
    have hfs (b : κ) (hb : b∈s) := hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (add_le_add_left (ih hfs) _).trans
      (Real.add_rpow_le_rpow_add hfa (Finset.sum_nonneg hfs) hp)

theorem rpow_superadd_with_pair_gain {κ : Type*} [DecidableEq κ]
    (s : Finset κ) (f : κ→ℝ) (hf : ∀ i∈s,0≤f i)
    {a b : κ} (ha : a∈s) (hb : b∈s) (hne : a≠b) {p : ℝ} (hp : 1≤p) :
    (∑ i∈s,(f i)^p) + ((f a+f b)^p - ((f a)^p+(f b)^p)) ≤ (∑ i∈s, f i)^p := by
  let q := (s.erase a).erase b
  have hb' := Finset.mem_erase.mpr ⟨hne.symm,hb⟩
  have h0sum : (∑ i∈s,f i) = (f a+f b)+∑ i∈q,f i := by
    have h1 := Finset.sum_erase_add s f ha
    have h2 := Finset.sum_erase_add (s.erase a) f hb'
    dsimp [q]
    linarith only [h1,h2]
  have h1sum : (∑ i∈s,(f i)^p) = (f a)^p+(f b)^p+∑ i∈q,(f i)^p := by
    have h1 := Finset.sum_erase_add s (fun i => (f i)^p) ha
    have h2 := Finset.sum_erase_add (s.erase a) (fun i => (f i)^p) hb'
    dsimp [q]
    linarith only [h1,h2]
  have hq (c : κ) (hc : c∈q) : 0≤f c :=
    hf c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
  rw [h0sum,h1sum]
  have hg := Real.add_rpow_le_rpow_add (add_nonneg (hf a ha) (hf b hb)) (Finset.sum_nonneg hq) hp
  have hh := rpow_superadd_sum q f hq hp
  linarith only [hg,hh]

#print axioms rpow_superadd_with_pair_gain
end FlintHills
