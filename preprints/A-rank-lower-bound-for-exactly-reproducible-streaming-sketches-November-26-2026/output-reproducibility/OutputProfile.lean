import Median
import Mathlib.Data.Finsupp.Multiset

open scoped BigOperators
namespace CanonicalSketch

variable {K S O J : Type*} [Fintype K] [DecidableEq K]

def histogram (w : List K) : Hist K := fun i => w.count i

lemma histogram_append (x y : List K) : histogram (x++y)=histogram x+histogram y := by
  funext i
  simp [histogram,List.count_append]

lemma histogram_mass (w : List K) : mass (histogram w)=w.length := by
  have h := Multiset.sum_count_eq_card (m := (w:Multiset K)) (fun _ _ => Finset.mem_univ _)
  simpa [mass,histogram] using h

lemma histogram_surj (x : Hist K) : ∃ w : List K, histogram w=x := by
  classical
  let f : K→₀ ℕ := Finsupp.equivFunOnFinite.symm x
  obtain ⟨w,hw⟩ := Quotient.exists_rep f.toMultiset
  refine ⟨w,?_⟩
  funext i
  unfold histogram
  rw [←Multiset.coe_count]
  have hw' : (w:Multiset K)=f.toMultiset := hw
  rw [hw',Finsupp.count_toMultiset]
  rfl

noncomputable def repr (x : Hist K) : List K := (histogram_surj x).choose

lemma hist_repr (x : Hist K) : histogram (repr x)=x := (histogram_surj x).choose_spec

def run (step : S→K→S) (init : S) (w : List K) : S := w.foldl step init

def Reproducible (step : S→K→S) (init : S) (out : ℕ→S→O) : Prop :=
  ∀ u v, histogram u=histogram v → out u.length (run step init u)=out v.length (run step init v)

lemma reproducible_iff_perm (step : S→K→S) (init : S) (out : ℕ→S→O) :
    Reproducible step init out ↔
       ∀ u v : List K, u.Perm v → out u.length (run step init u)=out v.length (run step init v) := by
  constructor
  · intro h u v hv
    exact h u v (funext (List.perm_iff_count.mp hv))
  · intro h u v hv
    exact h u v (List.perm_iff_count.mpr (fun i => congrFun hv i))

noncomputable def outputOn (step : S→K→S) (init : S) (out : ℕ→S→O) (x : Hist K) : O :=
  out (repr x).length (run step init (repr x))

noncomputable def continuation (step : S→K→S) (init : S) (out : ℕ→S→O) (x z : Hist K) : O :=
  outputOn step init out (x+z)

lemma continuation_congruent (step : S→K→S) (init : S) (out : ℕ→S→O) :
    Congruent (continuation step init out) := by
  intro x y h z
  funext w
  simpa only [continuation,add_assoc] using congrFun h (z+w)

lemma outputOn_eq (step : S→K→S) (init : S) (out : ℕ→S→O)
    (hp : Reproducible step init out) (w : List K) :
    outputOn step init out (histogram w)=out w.length (run step init w) := by
  apply hp
  exact hist_repr _

lemma equal_state_same_profile (step : S→K→S) (init : S) (out : ℕ→S→O)
    (hp : Reproducible step init out) (x y : Hist K) (hm : mass x=mass y)
    (hr : run step init (repr x)=run step init (repr y)) :
    continuation step init out x=continuation step init out y := by
  funext z
  have hx : histogram (repr x ++ repr z)=x+z := by rw [histogram_append,hist_repr,hist_repr]
  have hy : histogram (repr y ++ repr z)=y+z := by rw [histogram_append,hist_repr,hist_repr]
  have hn (x : Hist K) : (repr x).length=mass x := by rw [←histogram_mass,hist_repr]
  change outputOn step init out (x+z)=outputOn step init out (y+z)
  rw [←hx,←hy,outputOn_eq step init out hp,outputOn_eq step init out hp]
  simp only [List.length_append,run,List.foldl_append]
  have hr' : (repr x).foldl step init=(repr y).foldl step init := hr
  rw [hn x,hn y,hn z,hm,hr']

/-- No canonical raw state is needed: distinguishable continuation profiles
at the same length inject into the machine's physical states. -/
noncomputable def profileEmbedding (step : S→K→S) (init : S) (out : ℕ→S→O)
    (hp : Reproducible step init out) (n : ℕ) :
    {p : Hist K→O // ∃ x, mass x=n ∧ continuation step init out x=p} ↪
      {s : S // ∃ w : List K, w.length=n ∧ run step init w=s} := by
  classical
  let x (p : {p : Hist K→O // ∃ x, mass x=n ∧ continuation step init out x=p}) := p.property.choose
  have hx (p : {p : Hist K→O // ∃ x, mass x=n ∧ continuation step init out x=p}) :
      mass (x p)=n ∧ continuation step init out (x p)=p.val := p.property.choose_spec
  refine ⟨fun p => ⟨run step init (repr (x p)),repr (x p),?_,rfl⟩,?_⟩
  · rw [←histogram_mass,hist_repr,(hx _).1]
  · intro p q h
    have h' := equal_state_same_profile step init out hp (x p) (x q)
      ((hx p).1.trans (hx q).1.symm) (congrArg Subtype.val h)
    exact Subtype.ext ((hx p).2.symm.trans (h'.trans (hx q).2))

theorem reproducible_rank_output_bound [Fintype J]
    (step : S→K→S) (init : S) (out : ℕ→S→J→ℝ) (hp : Reproducible step init out)
    (Q : J→K→ℝ) (eps : ℝ) (he : 0≤eps)
    (acc : ∀ j w, |evalHist (Q j) (histogram w)-out w.length (run step init w) j|≤eps*w.length) :
    ∃ r : ℕ, (∃ A : J→K→ℝ, (∀ j i, |Q j i-A j i|≤eps) ∧
      Module.finrank ℝ (LinearMap.range (matrixLin A)) ≤ r) ∧
    ∀ (n m : ℕ), ({s : S // ∃ w : List K, w.length=n ∧ run step init w=s} ↪ Fin m) →
      (r+n-1).choose n ≤ m := by
  let P := continuation step init out
  have ha (j : J) (x : Hist K) : |evalHist (Q j) x-P x 0 j|≤eps*mass x := by
    have hw := acc j (repr x)
    rw [←histogram_mass,hist_repr] at hw
    simpa [P,continuation,outputOn,←histogram_mass (repr x),hist_repr] using hw
  obtain ⟨r,hA,H⟩ := canonical_numeric_bound P (continuation_congruent step init out)
    Q (fun j p => p 0 j) eps he ha
  exact ⟨r,hA,fun n m code => H n m ((profileEmbedding step init out hp n).trans code)⟩

theorem reproducible_median_output_bound [LinearOrder K]
    (step : S→K→S) (init : S) (out : ℕ→S→K) (hp : Reproducible step init out)
    (eps : ℝ) (he : 0≤eps)
    (acc : ∀ w, MedianAnswer eps (histogram w) (out w.length (run step init w))) :
    ∃ r : ℕ, (∃ A : K→K→ℝ, (∀ j i, |(if i≤j then 1 else 0)-A j i|≤2*eps) ∧
      Module.finrank ℝ (LinearMap.range (matrixLin A)) ≤ r) ∧
    ∀ (n m : ℕ), ({s : S // ∃ w : List K, w.length=n ∧ run step init w=s} ↪ Fin m) →
      (r+n-1).choose n ≤ m := by
  let P := continuation step init out
  have ha (x : Hist K) : MedianAnswer eps x (P x 0) := by
    have hw := acc (repr x)
    rw [hist_repr] at hw
    simpa [P,continuation,outputOn,←histogram_mass (repr x),hist_repr] using hw
  obtain ⟨r,hA,H⟩ := median_forces_rank_growth P (continuation_congruent step init out)
    (fun _ p=>p 0) eps he ha
  exact ⟨r,hA,fun n m code => H n m ((profileEmbedding step init out hp n).trans code)⟩

#print axioms reproducible_rank_output_bound
#print axioms reproducible_median_output_bound
end CanonicalSketch
