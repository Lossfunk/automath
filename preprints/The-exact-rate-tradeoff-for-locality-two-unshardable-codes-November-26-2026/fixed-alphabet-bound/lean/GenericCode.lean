import RecoveryLinear
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset

open Finset Submodule
open scoped BigOperators
namespace Unshardable
variable {F G M : Type*} [Field F] [Fintype F] [Fintype M] [DecidableEq M]
  [Fintype G] [DecidableEq G]
variable (g : M → G)

def requestCount (n k : ℕ) := n.choose k + k*n.choose (k-1)

abbrev Layer (V : Type*) [Fintype V] [DecidableEq V] (t : ℕ) :=
  (Finset.univ : Finset V).powersetCard t

abbrev Request (G M : Type*) [Fintype G] [Fintype M] [DecidableEq G] [DecidableEq M] :=
  (Layer (G⊕M) (Fintype.card M)) ⊕ (M × Layer (G⊕M) (Fintype.card M-1))

def requestSet (j : Request G M) : Finset (G⊕M) :=
  match j with
  | Sum.inl s => s.val
  | Sum.inr (_,s) => s.val

noncomputable def requestBase (j : Request G M) : Submodule F (M → F) :=
  match j with
  | Sum.inl s => differenceSpace g s.val
  | Sum.inr (i,s) => differenceSpace g s.val ⊔ F ∙ basisAt i

lemma request_card :
    Fintype.card (Request G M) = requestCount (Fintype.card G+Fintype.card M) (Fintype.card M) := by
  simp only [Request,Layer,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,
    Finset.card_powersetCard,Finset.card_univ,requestCount]

lemma rank_survival_le (a : G → M → F) (T : Finset (G⊕M)) :
    Module.finrank F (survivalSpan g a T) ≤ T.card := by
  rw [survivalSpan]
  have he : column g a '' (T : Set (G⊕M)) =
      Set.range (fun x : T => column g a x.val) := by
    ext v; exact ⟨fun ⟨x,hx,he⟩ => ⟨⟨x,hx⟩,he⟩,fun ⟨x,hx⟩ => ⟨x.val,x.property,hx⟩⟩
  rw [he]
  simpa using finrank_range_le_card (R:=F) (fun x : T => column g a x.val)

lemma rank_add_at_most_one (P : Submodule F (M → F)) (i : M) :
    Module.finrank F (↥(P ⊔ F ∙ basisAt i) : Type _) ≤ Module.finrank F P+1 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq P (F ∙ basisAt i)
  have hn : basisAt (F:=F) i ≠ 0 := by
    intro hz
    have he := congrFun hz i
    simp [basisAt] at he
  rw [finrank_span_singleton hn] at h
  omega

theorem anchors_for_all_sets (hk : 1≤Fintype.card M)
    (hq : requestCount (Fintype.card G+Fintype.card M) (Fintype.card M)<Fintype.card F) :
    ∃ a : G → M → F,
      (∀ T : Finset (G⊕M), T.card=Fintype.card M → survivalSpan g a T=⊤) ∧
      (∀ T : Finset (G⊕M), T.card=Fintype.card M-1 → ∀ i : M,
        basisAt (F:=F) i ∈ survivalSpan g a T ↔ basisAt (F:=F) i ∈ differenceSpace g T) := by
  classical
  let W : Request G M → Submodule F (M → F) := requestBase g
  let choices : Request G M → Finset G := fun j => groups g (requestSet j)
  let shifts : Request G M → G → M → F := fun j => anchorsOffset g (requestSet j)
  let k := Fintype.card M
  have hr : Module.finrank F (M → F)=k := Module.finrank_fintype_fun_eq_card F
  have req : ∀ j, Module.finrank F (W j)+(choices j).card ≤ Module.finrank F (M → F) := by
    intro j
    rw [hr]
    cases j with
    | inl t =>
      change Module.finrank F (differenceSpace (F:=F) g t.val)+(groups g t.val).card≤k
      rw [difference_rank]
      exact (Finset.mem_powersetCard.mp t.property).2.le
    | inr it =>
      obtain ⟨i,t⟩ := it
      change Module.finrank F (↥(differenceSpace (F:=F) g t.val ⊔ F ∙ basisAt i) : Type _) +
        (groups g t.val).card≤k
      have hc := (Finset.mem_powersetCard.mp t.property).2
      have hp := rank_add_at_most_one (differenceSpace (F:=F) g t.val) i
      have hd := difference_rank (F:=F) g t.val
      change t.val.card=k-1 at hc
      omega
  obtain ⟨a,ha⟩ := generic_anchors W choices shifts (by rw [hr]; exact hk)
    (by rw [request_card]; exact hq) req
  refine ⟨a,?_,?_⟩
  · intro T hT
    let j : Request G M := Sum.inl ⟨T,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hT⟩⟩
    have hh := ha j
    have hsp : anchored W choices shifts a Finset.univ j=survivalSpan g a T := by
      rw [survivalSpan_decompose]
      simp only [anchored,Finset.univ_inter]
      rfl
    rw [hsp] at hh
    change _ = Module.finrank F (differenceSpace (F:=F) g T)+(groups g T).card at hh
    rw [difference_rank,hT] at hh
    exact Submodule.eq_top_of_finrank_eq (hh.trans hr.symm)
  · intro T hT i
    constructor
    · intro hmem
      by_cases hn : basisAt (F:=F) i ∈ differenceSpace g T
      · exact hn
      exfalso
      let j : Request G M := Sum.inr (i,⟨T,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hT⟩⟩)
      have hh := ha j
      have hsp : anchored W choices shifts a Finset.univ j =
          survivalSpan g a T ⊔ F ∙ basisAt i := by
        rw [survivalSpan_decompose]
        simp only [anchored,Finset.univ_inter]
        change (differenceSpace (F:=F) g T ⊔ F ∙ basisAt i) ⊔ _ =
          differenceSpace (F:=F) g T ⊔ _ ⊔ F ∙ basisAt i
        ac_rfl
      have hsp' : anchored W choices shifts a Finset.univ j=survivalSpan g a T :=
        hsp.trans (sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem))
      rw [hsp'] at hh
      change _ = Module.finrank F (↥(differenceSpace (F:=F) g T ⊔ F ∙ basisAt i) : Type _) +
        (groups g T).card at hh
      rw [increase_rank hn,Nat.add_right_comm,difference_rank] at hh
      have hle := rank_survival_le g a T
      omega
    · intro hi; exact difference_le_survival g a T hi

def encode (a : G → M → F) (m : M → F) (w : G⊕M) : F :=
  ∑ i, m i * column g a w i

def pairEval (x : M → F) : (M → F) →ₗ[F] F :=
  ∑ i : M, x i • LinearMap.proj i

lemma pairEval_apply (x y : M → F) : pairEval x y=∑ i, x i*y i := by
  simp [pairEval,LinearMap.sum_apply,smul_eq_mul]

lemma decode_span (a : G → M → F) (T : Finset (G⊕M)) (i : M) :
    Determines (encode g a) T i ↔ basisAt (F:=F) i∈survivalSpan g a T := by
  classical
  have ev (x : M→F) : pairEval x (basisAt i)=x i := by
    rw [pairEval_apply]
    simp [basisAt,Pi.single_apply,Finset.sum_ite_eq']
  constructor
  · intro H
    by_contra hn
    obtain ⟨f,hf,hzero⟩ := (survivalSpan g a T).exists_dual_map_eq_bot_of_nmem hn inferInstance
    let x : M → F := fun j => f (basisAt j)
    have hx (y : M → F) : pairEval x y=f y := by
      rw [pairEval_apply]
      have hy : ∑ j : M, y j • basisAt (F:=F) j = y := by
        funext z
        simp [basisAt,Pi.single_apply,Finset.sum_ite_eq']
      conv_rhs => rw [← hy, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp [x,smul_eq_mul,mul_comm]
    have hc (w : G⊕M) (hw : w∈T) : encode g a x w=encode g a 0 w := by
      have hmem : f (column g a w) ∈ (survivalSpan g a T).map f :=
        ⟨column g a w,Submodule.subset_span ⟨w,hw,rfl⟩,rfl⟩
      rw [hzero,Submodule.mem_bot] at hmem
      simp [encode,← pairEval_apply,hx,hmem]
    have hb : x i=0 := H x 0 hc
    exact hf hb
  · intro hb x y hxy
    let d := pairEval x - pairEval y
    have hd : survivalSpan g a T ≤ LinearMap.ker d := by
      apply Submodule.span_le.mpr
      rintro _ ⟨w,hw,rfl⟩
      apply LinearMap.mem_ker.mpr
      simpa [d,pairEval_apply,encode] using sub_eq_zero.mpr (hxy w hw)
    have hs := LinearMap.mem_ker.mp (hd hb)
    change pairEval x (basisAt i)-pairEval y (basisAt i)=0 at hs
    rw [ev,ev] at hs
    exact sub_eq_zero.mp hs

#print axioms anchors_for_all_sets
#print axioms decode_span
end Unshardable
