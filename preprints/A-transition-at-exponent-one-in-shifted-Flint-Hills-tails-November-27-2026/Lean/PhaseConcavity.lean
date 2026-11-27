import PhaseInfinite
import Mathlib.Analysis.MeanInequalitiesPow
open scoped Topology BigOperators
open Filter Set
namespace FlintHills

theorem rpow_merge_strict {a b p : ℝ} (ha : 0<a) (hb : 0<b) (hp : p<1) :
    (a+b)^p < a^p+b^p := by
  have hZ := add_pos ha hb
  have h1 : a/(a+b) < 1 := (div_lt_one hZ).mpr (by linarith)
  have h2 : b/(a+b) < 1 := (div_lt_one hZ).mpr (by linarith)
  have h := add_lt_add (Real.self_lt_rpow_of_lt_one (div_pos ha hZ) h1 hp)
    (Real.self_lt_rpow_of_lt_one (div_pos hb hZ) h2 hp)
  rw [Real.div_rpow ha.le hZ.le,Real.div_rpow hb.le hZ.le,← add_div,← add_div,
    div_self hZ.ne'] at h
  simpa using (lt_div_iff₀ (Real.rpow_pos_of_pos hZ p)).mp h

theorem rpow_subadd_sum {κ : Type*} (s : Finset κ) (f : κ→ℝ)
    (hf : ∀ i∈s, 0≤f i) {p : ℝ} (h0 : 0<p) (h1 : p≤1) :
    (∑ i∈s, f i)^p ≤ ∑ i∈s,(f i)^p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow h0.ne']
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self _ _)
    have hfs (b : κ) (hb : b∈s) := hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (Real.rpow_add_le_add_rpow hfa (Finset.sum_nonneg hfs) h0.le h1).trans
      (add_le_add_left (ih hfs) _)

theorem rpow_subadd_with_pair_penalty {κ : Type*} [DecidableEq κ]
    (s : Finset κ) (f : κ→ℝ) (hf : ∀ i∈s, 0≤f i)
    {a b : κ} (ha : a∈s) (hb : b∈s) (hne : a≠b) {p : ℝ}
    (h0 : 0<p) (h1 : p≤1) :
    (∑ i∈s, f i)^p ≤
      (∑ i∈s, (f i)^p) - ((f a)^p+(f b)^p-(f a+f b)^p) := by
  let q := (s.erase a).erase b
  have hb' := Finset.mem_erase.mpr ⟨hne.symm,hb⟩
  have h0sum : (∑ i∈s, f i) = (f a+f b) + ∑ i∈q, f i := by
    have h1 := Finset.sum_erase_add s f ha
    have h2 := Finset.sum_erase_add (s.erase a) f hb'
    dsimp [q]
    linarith only [h1,h2]
  have h1sum : (∑ i∈s, (f i)^p) = (f a)^p+(f b)^p+ ∑ i∈q, (f i)^p := by
    have h1 := Finset.sum_erase_add s (fun i => (f i)^p) ha
    have h2 := Finset.sum_erase_add (s.erase a) (fun i => (f i)^p) hb'
    dsimp [q]
    linarith only [h1,h2]
  have hq (c : κ) (hc : c∈q) : 0≤f c :=
    hf c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
  rw [h0sum,h1sum]
  have hg := Real.rpow_add_le_add_rpow (add_nonneg (hf a ha) (hf b hb))
    (Finset.sum_nonneg hq) h0.le h1
  have hh := rpow_subadd_sum q f hq h0 h1
  linarith only [hg,hh]
#print axioms rpow_subadd_with_pair_penalty
end FlintHills
