import PolicyBlock
import Amplify

noncomputable section
open scoped BigOperators
namespace UniformPolicy
attribute [local instance] Classical.propDecidable

namespace Query
variable {T O Y Z : Type} [Fintype O]

def collect : (n : ℕ) → (Fin n → Query T O Y) → Query T O (List Y)
  | 0, _ => .pure []
  | n+1, ps => (ps 0).bind fun y => (collect n (fun j => ps j.succ)).bind fun ys => .pure (y::ys)

theorem collect_law (L : QueryLaw T O) (n : ℕ) (ps : Fin n→Query T O Y)
    (F : ℕ→List Y→ℝ) :
    (collect n ps).expectDepth L F =
      ∑ w : (∀ j,(ps j).Leaf), (∏ j,(ps j).leafMass L (w j)) *
        F (∑ j,(ps j).leafDepth (w j)) (List.ofFn (fun j => (ps j).leafValue (w j))) := by
  induction n generalizing F with
  | zero =>
    letI : Unique (∀ j : Fin 0,(ps j).Leaf) := inferInstance
    simp [collect,expectDepth]
  | succ n ih =>
    rw [collect,expectDepth_bind,expectDepth_leaves]
    let e := Fin.consEquiv (fun j => (ps j).Leaf)
    have he : (∑ w : (∀ j,(ps j).Leaf), (∏ j,(ps j).leafMass L (w j)) *
        F (∑ j,(ps j).leafDepth (w j)) (List.ofFn (fun j => (ps j).leafValue (w j)))) =
        ∑ v : (ps 0).Leaf × (∀ j : Fin n,(ps j.succ).Leaf),
          (∏ j,(ps j).leafMass L ((e v) j)) *
        F (∑ j,(ps j).leafDepth ((e v) j)) (List.ofFn (fun j => (ps j).leafValue ((e v) j))) := by
      exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    rw [he,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    simp only [expectDepth_bind,expectDepth,add_zero,ih]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have h0 : e (a,b) 0=a := by simp [e,Fin.consEquiv]
    have hs (j : Fin n) : e (a,b) j.succ=b j := by simp [e,Fin.consEquiv]
    rw [Fin.prod_univ_succ,Fin.sum_univ_succ,List.ofFn_succ]
    simp only [h0,hs,mul_assoc]

end Query

variable {T : Type}

abbrev Schedule (T : Type) (J N : ℕ) := Fin N→T × Option (Fin (J+1))

def blockQuery (origin Δ : ℝ) (m J N B : ℕ) (s : Schedule T J N) :
    Query T SignedPair (Option (ℝ→ℝ)) :=
  ((Query.collect N (fun j => vectorSeedTree (s j).1 origin Δ m J (s j).2)).cut B).bind
    (fun R => .pure (R.map (fun ys t => (ys.map (fun y => y t)).sum/(N:ℝ))))

theorem blockQuery_capped (origin Δ : ℝ) (m J N B : ℕ) (s : Schedule T J N)
    (oracle : ℕ→T→SignedPair) (i : ℕ) :
    ((blockQuery origin Δ m J N B s).run oracle i).1 ≤ B := by
  simp only [blockQuery,Query.run_bind,Query.run,Nat.add_zero]
  exact Query.run_cut_capped _ _ _ _

def packTrace (origin Δ : ℝ) (m J N : ℕ) (s : Schedule T J N)
    (w : ∀ j,(vectorSeedTree (s j).1 origin Δ m J (s j).2).Leaf) : BlockTrace T origin Δ m J N :=
  fun j => ⟨s j,w j⟩

theorem blockQuery_law (L : QueryLaw T SignedPair) (origin Δ : ℝ) (m J N B : ℕ) (s : Schedule T J N)
    (F : Option (ℝ→ℝ)→ℝ) :
    (blockQuery origin Δ m J N B s).expect L F =
      ∑ w : (∀ j,(vectorSeedTree (s j).1 origin Δ m J (s j).2).Leaf),
      (∏ j,(vectorSeedTree (s j).1 origin Δ m J (s j).2).leafMass L (w j)) *
        F (if tooExpensive origin Δ m J N B (packTrace origin Δ m J N s w)
          then none else some (uncappedCurve origin Δ m J N (packTrace origin Δ m J N s w))) := by
  simp only [blockQuery,Query.expect_bind,Query.expect,Query.expectDepth_cut,Query.collect_law]
  apply Finset.sum_congr rfl
  intro w _
  have h (f : ℝ) : (List.map (fun y : ℝ→ℝ => y f)
      (List.ofFn (fun j => (vectorSeedTree (s j).1 origin Δ m J (s j).2).leafValue (w j)))).sum =
      ∑ j,panelFunction origin Δ m J ((packTrace origin Δ m J N s w) j) f := by
    rw [List.map_ofFn,list_sum_ofFn]
    rfl
  by_cases hb : tooExpensive origin Δ m J N B (packTrace origin Δ m J N s w)
  · have hn : ¬ (∑ j,(vectorSeedTree (s j).1 origin Δ m J (s j).2).leafDepth (w j))≤B :=
      not_le.mpr hb
    simp [hb,hn]
  · have hn : (∑ j,(vectorSeedTree (s j).1 origin Δ m J (s j).2).leafDepth (w j))≤B :=
      le_of_not_gt hb
    simp only [hb,hn,if_true,if_false,Option.map]
    have he : (fun t => (List.map (fun y : ℝ→ℝ => y t)
        (List.ofFn (fun j => (vectorSeedTree (s j).1 origin Δ m J (s j).2).leafValue (w j)))).sum/(N:ℝ)) =
          uncappedCurve origin Δ m J N (packTrace origin Δ m J N s w) := by
      funext t
      rw [uncappedCurve,h]
    rw [he]

end UniformPolicy
#print axioms UniformPolicy.blockQuery_capped
#print axioms UniformPolicy.blockQuery_law

namespace UniformPolicy
open PairedDiscordance
attribute [local instance] Classical.propDecidable
variable {T : Type} [Fintype T] [Nonempty T]

def scheduleMass (J N : ℕ) (s : Schedule T J N) : ℝ :=
  ∏ j,(Fintype.card T:ℝ)⁻¹ * levelSeedWeight J (s j).2

def scheduleSplit (origin Δ : ℝ) (m J N : ℕ) :
    (Σ s : Schedule T J N, ∀ j,(vectorSeedTree (s j).1 origin Δ m J (s j).2).Leaf) ≃
      BlockTrace T origin Δ m J N where
  toFun v := packTrace origin Δ m J N v.1 v.2
  invFun w := ⟨(fun j => (w j).1),fun j => (w j).2⟩
  left_inv := by intro ⟨s,w⟩; rfl
  right_inv := by intro w; funext j; change Sigma.mk (w j).1 (w j).2 = w j; exact Sigma.eta _

theorem randomizedBlock_law (L : QueryLaw T SignedPair) (origin Δ : ℝ) (m J N B : ℕ)
    (F : (ℝ→ℝ)→ℝ) :
    (∑ s : Schedule T J N, scheduleMass J N s *
      (blockQuery origin Δ m J N B s).expect L (fun R => F (R.getD (fun _ => 0)))) =
      ∑ w, panelBlockMass L origin Δ m J N w * F (reportedCurve origin Δ m J N B w) := by
  simp only [blockQuery_law,Finset.mul_sum]
  let term (v : Σ s : Schedule T J N, ∀ j,(vectorSeedTree (s j).1 origin Δ m J (s j).2).Leaf) :=
    scheduleMass J N v.1 * ((∏ j,(vectorSeedTree (v.1 j).1 origin Δ m J (v.1 j).2).leafMass L (v.2 j)) *
      F ((if tooExpensive origin Δ m J N B (packTrace origin Δ m J N v.1 v.2)
        then none else some (uncappedCurve origin Δ m J N (packTrace origin Δ m J N v.1 v.2))).getD (fun _ => 0)))
  change (∑ s : Schedule T J N, ∑ w,term ⟨s,w⟩) = _
  rw [← Fintype.sum_sigma term]
  apply Fintype.sum_equiv (scheduleSplit origin Δ m J N)
  intro x
  rcases x with ⟨s,w⟩
  have e : panelBlockMass L origin Δ m J N (packTrace origin Δ m J N s w) =
    scheduleMass J N s * ∏ j,(vectorSeedTree (s j).1 origin Δ m J (s j).2).leafMass L (w j) := by
    simp only [panelBlockMass,productMass,panelWeight,scheduleMass,packTrace]
    rw [Finset.prod_mul_distrib]
  change _ = panelBlockMass L origin Δ m J N (packTrace origin Δ m J N s w) * _
  have h : ((if tooExpensive origin Δ m J N B (packTrace origin Δ m J N s w)
      then none else some (uncappedCurve origin Δ m J N (packTrace origin Δ m J N s w))).getD
        (fun _ => 0)) = reportedCurve origin Δ m J N B (packTrace origin Δ m J N s w) := by
    unfold reportedCurve
    split <;> simp [*]
  dsimp only [term]
  change scheduleMass J N s * ((∏ j,(vectorSeedTree (s j).1 origin Δ m J (s j).2).leafMass L (w j)) * F _) =
    panelBlockMass L origin Δ m J N (packTrace origin Δ m J N s w) * F (reportedCurve origin Δ m J N B (packTrace origin Δ m J N s w))
  rw [h,e,mul_assoc]

end UniformPolicy
#print axioms UniformPolicy.randomizedBlock_law

namespace UniformPolicy
open PairedDiscordance
variable {T : Type}

def studyQuery (origin Δ : ℝ) (m J N B k : ℕ) (s : Fin k→Schedule T J N) :
    Query T SignedPair (List (Option (ℝ→ℝ))) :=
  Query.collect k (fun j => blockQuery origin Δ m J N B (s j))

theorem Query.collect_capped {T O Y : Type} [Fintype O] (n b : ℕ)
    (p : Fin n→Query T O Y) (oracle : ℕ→T→O)
    (hp : ∀ j i,((p j).run oracle i).1≤b) (i : ℕ) :
    ((Query.collect n p).run oracle i).1≤n*b := by
  induction n generalizing i with
  | zero => simp [Query.collect,Query.run]
  | succ n ih =>
    simp only [Query.collect,Query.run_bind,Query.run,add_zero,Nat.succ_mul]
    exact (Nat.add_le_add (hp 0 _) (ih (fun j => p j.succ) (fun j i => hp j.succ i) _)).trans_eq (Nat.add_comm _ _)

theorem studyQuery_capped (origin Δ : ℝ) (m J N B k : ℕ) (s : Fin k→Schedule T J N)
    (oracle : ℕ→T→SignedPair) (i : ℕ) :
    ((studyQuery origin Δ m J N B k s).run oracle i).1≤k*B :=
  Query.collect_capped k B _ oracle (fun j i => blockQuery_capped origin Δ m J N B (s j) oracle i) i

def twoBracketQuery (τ Δ ε : ℝ) (m J N B k : ℕ) (l u : Fin k→Schedule T J N) :
    Query T SignedPair (ℝ→ℝ×ℝ) :=
  (studyQuery τ Δ m J N B k l).bind (fun L =>
    (studyQuery (τ-Δ) Δ m J N B k u).bind (fun U =>
      .pure (fun t =>
        let a := median (L.map (fun f => (f.getD (fun _ => 0)) t))
        let b := median (U.map (fun f => (f.getD (fun _ => 0)) t))
        if a-ε/4≤b+ε/4 then (a-ε/4,b+ε/4) else (0,1))))

theorem twoBracketQuery_capped (τ Δ ε : ℝ) (m J N B k : ℕ) (l u : Fin k→Schedule T J N)
    (oracle : ℕ→T→SignedPair) (i : ℕ) :
    ((twoBracketQuery τ Δ ε m J N B k l u).run oracle i).1≤2*k*B := by
  simp only [twoBracketQuery,Query.run_bind,Query.run,add_zero]
  have a := studyQuery_capped τ Δ m J N B k l oracle i
  have b := studyQuery_capped (τ-Δ) Δ m J N B k u oracle
    (i+((studyQuery τ Δ m J N B k l).run oracle i).1)
  rw [show 2*k*B=k*B+k*B by ring]
  exact Nat.add_le_add a b

end UniformPolicy
#print axioms UniformPolicy.twoBracketQuery_capped
