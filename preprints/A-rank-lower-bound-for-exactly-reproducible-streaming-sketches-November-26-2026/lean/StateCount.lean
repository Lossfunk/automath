import RankBound
import Mathlib.Data.Sym.Card

open scoped BigOperators
namespace CanonicalSketch
variable {K J S : Type*} [Fintype K] [Fintype J]

noncomputable def histFrom {r n : ℕ} [DecidableEq K] (b : Fin r→K) (s : Sym (Fin r) n) :
    Hist K := fun k => ∑ j, if k=b j then s.toMultiset.count j else 0

lemma histFrom_mass {r n : ℕ} [DecidableEq K] (b : Fin r→K) (s : Sym (Fin r) n) :
    mass (histFrom b s)=n := by
  unfold mass histFrom
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  exact (Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _)).trans s.property

lemma spread_real {r n : ℕ} [DecidableEq K] (b : Fin r→K) (s t : Sym (Fin r) n) :
    intReal (delta (histFrom b s) (histFrom b t)) =
    ∑ j, ((s.toMultiset.count j:ℝ)-(t.toMultiset.count j:ℝ)) • axis (b j) := by
  funext k
  simp only [intReal,delta,histFrom,Finset.sum_apply,Int.cast_sub,Int.cast_natCast,Nat.cast_sum,Int.cast_sum,
    Pi.smul_apply,smul_eq_mul,axis,←Finset.sum_sub_distrib]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  by_cases h:k=b j <;> simp [h]

lemma has_coordinate_frame (W : Submodule ℝ (K→ℝ)) [DecidableEq K] :
    ∃ b : Fin (Module.finrank ℝ ((K→ℝ) ⧸ W)) → K,
      LinearIndependent ℝ (fun j => W.mkQ (axis (b j))) := by
  have H : Submodule.span ℝ (Set.range fun i : K => W.mkQ (axis i)) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y,rfl⟩ := Submodule.mkQ_surjective W x
    have hsum : W.mkQ (∑ i, y i • axis i)=W.mkQ y := congrArg W.mkQ (sum_axis y)
    rw [←hsum,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  have H2 := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range fun i : K => W.mkQ (axis i))
  obtain ⟨f,hf,_,hl⟩ := H2
  choose b hb using hf
  have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : K => W.mkQ (axis i))) =
      Module.finrank ℝ ((K→ℝ) ⧸ W) := by rw [H,finrank_top]
  refine ⟨fun j => b (Fin.cast hdim.symm j),?_⟩
  have ht : LinearIndependent ℝ (fun j => W.mkQ (axis (b j))) := by
    simpa only [hb] using hl
  exact ht.comp _ (Fin.cast_injective _)

theorem same_mass_distinct_states (sketch : Hist K→S) (hs : Congruent sketch) (n : ℕ) :
    let r := Module.finrank ℝ ((K→ℝ) ⧸ Lspan (collisions sketch hs))
    Nonempty (Sym (Fin r) n ↪ {s : S // ∃ x : Hist K, mass x=n ∧ sketch x=s}) := by
  classical
  dsimp
  let W := Lspan (collisions sketch hs)
  obtain ⟨b,hb⟩ := has_coordinate_frame W
  refine ⟨⟨fun s => ⟨sketch (histFrom b s),histFrom b s,histFrom_mass b s,rfl⟩,?_⟩⟩
  intro x y he
  have hh : sketch (histFrom b x)=sketch (histFrom b y) := congrArg Subtype.val he
  let z := delta (histFrom b x) (histFrom b y)
  have hz : z ∈ collisions sketch hs :=
    ⟨_,_,(histFrom_mass b x).trans (histFrom_mass b y).symm,hh,rfl⟩
  have hW : intReal z ∈ W := Submodule.subset_span ⟨⟨z,hz⟩,rfl⟩
  have hQ : W.mkQ (intReal z) = 0 := (Submodule.Quotient.mk_eq_zero _).2 hW
  change W.mkQ (intReal (delta (histFrom b x) (histFrom b y)))=0 at hQ
  rw [spread_real,map_sum] at hQ
  simp_rw [map_smul] at hQ
  have hzero := linearIndependent_iff'.mp hb _ _ hQ
  apply Subtype.ext
  apply Multiset.ext.mpr
  intro i
  exact_mod_cast (sub_eq_zero.mp (hzero i (Finset.mem_univ i)))

/-- Simultaneously a lower bound on reachable length-n states and an entrywise
rank approximation of the query matrix, with the same rank parameter. -/
theorem canonical_rank_state_bound (sketch : Hist K→S) (hs : Congruent sketch)
    (Q : J→K→ℝ) (dec : J→S→ℝ) (eps : ℝ) (he : 0≤eps)
    (acc : ∀ j x, |evalHist (Q j) x-dec j (sketch x)|≤eps*mass x) :
    ∃ r : ℕ, (∃ A : J→K→ℝ, (∀ j i, |Q j i-A j i|≤eps) ∧
       Module.finrank ℝ (LinearMap.range (matrixLin A)) ≤ r) ∧
       ∀ n : ℕ, Nonempty (Sym (Fin r) n ↪ {s : S // ∃ x : Hist K, mass x=n ∧ sketch x=s}) := by
  exact ⟨_,sketch_forces_approx_rank sketch hs Q dec eps he acc,same_mass_distinct_states sketch hs⟩

theorem fixed_length_bound [Fintype S] (sketch : Hist K→S) (hs : Congruent sketch) (n : ℕ) :
    let r := Module.finrank ℝ ((K→ℝ) ⧸ Lspan (collisions sketch hs))
    (r+n-1).choose n ≤ Fintype.card S := by
  classical
  dsimp
  obtain ⟨e⟩ := same_mass_distinct_states sketch hs n
  have h := Fintype.card_le_of_injective (fun s => (e s).val)
    (fun _ _ he => e.injective (Subtype.ext he))
  simpa [Sym.card_sym_eq_choose] using h

theorem canonical_numeric_bound (sketch : Hist K→S) (hs : Congruent sketch)
    (Q : J→K→ℝ) (dec : J→S→ℝ) (eps : ℝ) (he : 0≤eps)
    (acc : ∀ j x, |evalHist (Q j) x-dec j (sketch x)|≤eps*mass x) :
    ∃ r : ℕ, (∃ A : J→K→ℝ, (∀ j i, |Q j i-A j i|≤eps) ∧
       Module.finrank ℝ (LinearMap.range (matrixLin A)) ≤ r) ∧
    ∀ (n m : ℕ), ({s : S // ∃ x : Hist K, mass x=n ∧ sketch x=s} ↪ Fin m) →
      (r+n-1).choose n ≤ m := by
  obtain ⟨r,hA,hh⟩ := canonical_rank_state_bound sketch hs Q dec eps he acc
  refine ⟨r,hA,?_⟩
  intro n m code
  obtain ⟨e⟩ := hh n
  have h := Fintype.card_le_of_injective (code ∘ e) (code.injective.comp e.injective)
  simpa [Sym.card_sym_eq_choose] using h

#print axioms canonical_numeric_bound
#print axioms canonical_rank_state_bound
#print axioms fixed_length_bound
end CanonicalSketch

namespace CanonicalSketch
variable {K J S : Type*} [Fintype K] [Fintype J]

lemma congruent_of_merge (sketch : Hist K→S) (merge : S→S→S)
    (h : ∀ x y, sketch (x+y)=merge (sketch x) (sketch y)) : Congruent sketch := by
  intro x y e z
  rw [h,h,e]

/-- Supplying the stream length externally to the decoder does not change
the lower bound on the number of distinct states at that same length. -/
theorem canonical_numeric_bound_public_length (sketch : Hist K→S) (hs : Congruent sketch)
    (Q : J→K→ℝ) (dec : J→ℕ→S→ℝ) (eps : ℝ) (he : 0≤eps)
    (acc : ∀ j x, |evalHist (Q j) x-dec j (mass x) (sketch x)|≤eps*mass x) :
    ∃ r : ℕ, (∃ A : J→K→ℝ, (∀ j i, |Q j i-A j i|≤eps) ∧
       Module.finrank ℝ (LinearMap.range (matrixLin A)) ≤ r) ∧
    ∀ (n m : ℕ), ({s : S // ∃ x : Hist K, mass x=n ∧ sketch x=s} ↪ Fin m) →
      (r+n-1).choose n ≤ m := by
  let f (x : Hist K) := (mass x,sketch x)
  have hf : Congruent f := by
    intro x y e z
    have hmass : mass x=mass y := congrArg Prod.fst e
    have hstate : sketch x=sketch y := congrArg Prod.snd e
    refine Prod.ext ?_ (hs x y hstate z)
    simp only [f,mass,Pi.add_apply,Finset.sum_add_distrib]
    change mass x + mass z = mass y + mass z
    rw [hmass]
  obtain ⟨r,hA,H⟩ := canonical_numeric_bound f hf Q (fun j u=>dec j u.1 u.2) eps he acc
  refine ⟨r,hA,fun n m code => H n m (Function.Embedding.trans ?_ code)⟩
  refine ⟨fun u => ⟨u.val.2,?_⟩,?_⟩
  · obtain ⟨x,hx,h⟩ := u.property
    exact ⟨x,hx,congrArg Prod.snd h⟩
  · intro u v h
    have hu : u.val.1=n := by
      obtain ⟨x,hx,e⟩ := u.property
      exact (congrArg Prod.fst e).symm.trans hx
    have hv : v.val.1=n := by
      obtain ⟨x,hx,e⟩ := v.property
      exact (congrArg Prod.fst e).symm.trans hx
    exact Subtype.ext (Prod.ext (hu.trans hv.symm) (congrArg Subtype.val h))

#print axioms canonical_numeric_bound_public_length
end CanonicalSketch
