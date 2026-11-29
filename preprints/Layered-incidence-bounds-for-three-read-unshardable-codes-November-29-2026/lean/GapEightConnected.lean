import GapEightLayout

open Finset
namespace Unshardable.GapEight

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

/-- Sets grown from a point, adding a fresh site that shares some hit label. -/
inductive Cluster (I : X → Finset Y) : Finset X → Prop
  | single (v : X) : Cluster I {v}
  | grow {P : Finset X} {v : X} :
      Cluster I P → v ∉ P → (∃ y ∈ I v, y ∈ P.biUnion I) → Cluster I (insert v P)

theorem cover_of_clusters (I : X → Finset Y) (a limit : ℕ)
    (h : ∀ P : Finset X, P.card ≤ limit → Cluster I P → a * P.card ≤ (P.biUnion I).card)
    (E : Finset X) (hE : E.card ≤ limit) : a * E.card ≤ (E.biUnion I).card := by
  classical
  by_cases hEmpty : E = ∅
  · simp [hEmpty]
  have hne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
  obtain ⟨x,hx⟩ := hne
  let candidates := E.powerset.filter (Cluster I)
  have hm : {x} ∈ candidates := by simp [candidates,hx,Cluster.single]
  obtain ⟨P,hP,hmax⟩ := Finset.exists_max_image candidates Finset.card ⟨{x},hm⟩
  have hP' := Finset.mem_filter.mp hP
  have hPE := Finset.mem_powerset.mp hP'.1
  have hcl := hP'.2
  have hPn : 0 < P.card := by
    have H := hmax {x} hm
    simpa using H
  let R := E \ P
  have hRE : R ⊆ E := Finset.sdiff_subset
  have hR : R.card < E.card := by
    have H := Finset.card_sdiff_add_card_eq_card hPE
    change R.card + P.card = E.card at H
    omega
  have hDisj : Disjoint (P.biUnion I) (R.biUnion I) := by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    obtain ⟨r,hr,hyR⟩ := Finset.mem_biUnion.mp hy'
    obtain ⟨hrE,hrP⟩ := Finset.mem_sdiff.mp hr
    have hnew : insert r P ∈ candidates := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_powerset.mpr (Finset.insert_subset hrE hPE),Cluster.grow hcl hrP ⟨y,hyR,hy⟩⟩
    have HH := hmax _ hnew
    rw [Finset.card_insert_of_not_mem hrP] at HH
    omega
  have hC := h P ((Finset.card_le_card hPE).trans hE) hcl
  have hR' := cover_of_clusters I a limit h R ((le_of_lt hR).trans hE)
  have hUnion : P.biUnion I ∪ R.biUnion I = E.biUnion I := by
    apply Finset.ext
    intro y
    simp only [Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (⟨x,hx,hy⟩|⟨x,hx,hy⟩)
      · exact ⟨x,hPE hx,hy⟩
      · exact ⟨x,hRE hx,hy⟩
    · rintro ⟨x,hx,hy⟩
      by_cases hxP : x ∈ P
      · exact Or.inl ⟨x,hxP,hy⟩
      · exact Or.inr ⟨x,Finset.mem_sdiff.mpr ⟨hx,hxP⟩,hy⟩
  have hc := Finset.card_union_of_disjoint hDisj
  rw [hUnion] at hc
  have he : P.card + R.card = E.card := by
    rw [Nat.add_comm]
    exact Finset.card_sdiff_add_card_eq_card hPE
  rw [← he, Nat.mul_add, hc]
  exact Nat.add_le_add hC hR'
termination_by E.card
decreasing_by exact hR

#print axioms cover_of_clusters

def nextSites (adj : X → List X) (P : List X) : List X :=
  (P.flatMap adj).filter (fun x => decide (x ∉ P))

def checkHits (inc : X → List Y) (a : ℕ) (P : List X) : Bool :=
  decide (a * P.length ≤ (P.flatMap inc).dedup.length)

def growCheck (adj : X → List X) (inc : X → List Y) (a : ℕ) :
    ℕ → List X → Bool
  | 0, P => checkHits inc a P
  | t+1, P => checkHits inc a P &&
      (nextSites adj P).all fun x => growCheck adj inc a t (x :: P)

theorem build_checked {adj : X → List X} {inc : X → List Y} {a lim : ℕ}
    (hr : ∀ x, growCheck adj inc a (lim-1) [x] = true)
    (hAdj : ∀ x z, (∃ y ∈ inc x, y ∈ inc z) → z ∈ adj x)
    (P : Finset X) (hP : Cluster (fun x => (inc x).toFinset) P) (hlim : P.card ≤ lim) :
    ∃ L : List X, L.toFinset = P ∧ L.Nodup ∧ growCheck adj inc a (lim - P.card) L = true := by
  induction hP with
  | single v =>
    exact ⟨[v],by simp,by simp,by simpa using hr v⟩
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

theorem checked_coverage {adj : X → List X} {inc : X → List Y} {a lim : ℕ}
    (hr : ∀ x, growCheck adj inc a (lim-1) [x] = true)
    (hAdj : ∀ x z, (∃ y ∈ inc x, y ∈ inc z) → z ∈ adj x)
    (E : Finset X) (hE : E.card ≤ lim) :
    a * E.card ≤ (E.biUnion (fun x => (inc x).toFinset)).card := by
  apply cover_of_clusters _ a lim (E := E) _ hE
  intro P hp hc
  obtain ⟨L,hL,hN,hG⟩ := build_checked hr hAdj P hc hp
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

#print axioms checked_coverage
end Unshardable.GapEight
