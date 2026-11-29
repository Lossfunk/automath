import GapEightConnected

open Finset
namespace Unshardable.GapEight
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

inductive RootCluster (I : X → Finset Y) (root : X) : Finset X → Prop
  | single : RootCluster I root {root}
  | grow {P : Finset X} {v : X} : RootCluster I root P → v ∉ P →
      (∃ y ∈ I v, y ∈ P.biUnion I) → RootCluster I root (insert v P)

theorem prepend_root {I : X → Finset Y} {r z : X} {P : Finset X}
    (hP : RootCluster I r P) (hz : z ∉ P) (ha : ∃ y ∈ I r, y ∈ I z) :
    RootCluster I z (insert z P) := by
  induction hP with
  | single =>
    have hh : r ∉ ({z} : Finset X) := by
      simp only [Finset.mem_singleton,ne_eq] at hz ⊢
      exact Ne.symm hz
    obtain ⟨y,hy,hj⟩ := ha
    have hb : y ∈ ({z} : Finset X).biUnion I := Finset.mem_biUnion.mpr ⟨z,by simp,hj⟩
    rw [Finset.pair_comm]
    exact RootCluster.grow RootCluster.single hh ⟨y,hy,hb⟩
  | @grow Q w hQ hw hy ih =>
    have hh : z ∉ Q := fun hzQ => hz (Finset.mem_insert_of_mem hzQ)
    have hne : w ≠ z := fun h => hz (h ▸ Finset.mem_insert_self w Q)
    have hw' : w ∉ insert z Q := fun h => (Finset.mem_insert.mp h).elim hne hw
    obtain ⟨y,hy',hy''⟩ := hy
    obtain ⟨v,hv,hvy⟩ := Finset.mem_biUnion.mp hy''
    have hb : y ∈ (insert z Q).biUnion I := Finset.mem_biUnion.mpr ⟨v,Finset.mem_insert_of_mem hv,hvy⟩
    rw [Finset.insert_comm]
    exact RootCluster.grow (ih hh) hw' ⟨y,hy',hb⟩

theorem cluster_at {I : X → Finset Y} {P : Finset X} (hP : Cluster I P)
    (r : X) (hr : r ∈ P) : RootCluster I r P := by
  induction hP generalizing r with
  | single v =>
    obtain rfl : r = v := Finset.mem_singleton.mp hr
    exact RootCluster.single
  | @grow Q z hQ hz hy ih =>
    rcases Finset.mem_insert.mp hr with rfl | hQ'
    · obtain ⟨y,hy',hy''⟩ := hy
      obtain ⟨v,hv,hvy⟩ := Finset.mem_biUnion.mp hy''
      exact prepend_root (ih v hv) hz ⟨y,hvy,hy'⟩
    · exact RootCluster.grow (ih r hQ') hz hy

#print axioms cluster_at
theorem build_root_checked {adj : X → List X} {inc : X → List Y} {a lim : ℕ} {root : X}
    (hr : growCheck adj inc a (lim-1) [root] = true)
    (hAdj : ∀ x z, (∃ y ∈ inc x, y ∈ inc z) → z ∈ adj x)
    (P : Finset X) (hP : RootCluster (fun x => (inc x).toFinset) root P) (hlim : P.card ≤ lim) :
    ∃ L : List X, L.toFinset = P ∧ L.Nodup ∧ growCheck adj inc a (lim - P.card) L = true := by
  induction hP with
  | single =>
    exact ⟨[root],by simp,by simp,by simpa using hr⟩
  | @grow P v hP hv hy ih =>
    have he := Finset.card_insert_of_not_mem hv
    have hc : P.card < lim := by omega
    obtain ⟨L,hL,hN,hG⟩ := ih (by omega)
    obtain ⟨y,hy,hy'⟩ := hy
    obtain ⟨x,hx,hxy⟩ := Finset.mem_biUnion.mp hy'
    have hx' : x ∈ L := by simpa [← hL] using hx
    have hv' : v ∉ L := by simpa [← hL] using hv
    have hNext : v ∈ nextSites adj L := by
      simp only [nextSites,List.mem_filter,decide_eq_true_eq]
      exact ⟨List.mem_flatMap.mpr ⟨x,hx',hAdj x v ⟨y,by simpa using hxy,by simpa using hy⟩⟩,hv'⟩
    have hlim_eq : lim-P.card = (lim-(insert v P).card)+1 := by omega
    rw [hlim_eq,growCheck] at hG
    exact ⟨v::L,by simp [hL],by simp [hv',hN],List.all_eq_true.mp (Bool.and_eq_true_iff.mp hG).2 v hNext⟩

theorem root_checked_coverage {adj : X → List X} {inc : X → List Y} {a lim : ℕ} {root : X}
    (hr : growCheck adj inc a (lim-1) [root] = true)
    (hAdj : ∀ x z, (∃ y ∈ inc x, y ∈ inc z) → z ∈ adj x)
    (P : Finset X) (hp : P.card ≤ lim)
    (hc : RootCluster (fun x => (inc x).toFinset) root P) :
    a * P.card ≤ (P.biUnion (fun x => (inc x).toFinset)).card := by
  obtain ⟨L,hL,hN,hG⟩ := build_root_checked hr hAdj P hc hp
  have hcg : checkHits inc a L = true := by
    cases ht : lim - P.card with
    | zero => simpa [ht,growCheck] using hG
    | succ t =>
      rw [ht,growCheck] at hG
      exact (Bool.and_eq_true_iff.mp hG).1
  have hs : (L.flatMap inc).toFinset = P.biUnion (fun x => (inc x).toFinset) := by
    ext y
    simp only [List.mem_toFinset, List.mem_flatMap, Finset.mem_biUnion, ← hL]
  have hq : L.length = P.card := by rw [← hL, List.toFinset_card_of_nodup hN]
  have hT := of_decide_eq_true hcg
  change a * L.length ≤ (L.flatMap inc).dedup.length at hT
  have hv : (L.flatMap inc).dedup.toFinset = P.biUnion (fun x => (inc x).toFinset) := by
    rw [← hs]
    ext y; simp
  rw [hq, ← List.toFinset_card_of_nodup (List.nodup_dedup _),hv] at hT
  exact hT

#print axioms root_checked_coverage
end Unshardable.GapEight
