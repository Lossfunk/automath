import KneserColumn
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

namespace KneserIntegral.Fano
open Finset
set_option maxRecDepth 12000
set_option maxHeartbeats 18000000

abbrev Points := Fin 7
abbrev Choice := Fin 7 → Bool

def lines : Fin 7 → Finset Points :=
  ![{0,1,2},{0,3,4},{1,3,5},{2,4,5},{2,3,6},{1,4,6},{0,5,6}]
def antipodes : Fin 7 → Finset Points :=
  ![{4,5,6},{1,5,6},{0,4,6},{1,3,6},{1,4,5},{0,3,5},{1,3,4}]
def vertex (p : Fin 7 × Bool) : Finset Points := if p.2 then antipodes p.1 else lines p.1

def base : Choice := fun _ => false
def exchanged : Choice := ![false,true,true,false,false,true,true]

def pairsSimple : Prop :=
  ∀ x y : Fin 7 × Bool, x ≠ y → vertex x ≠ vertex y

theorem pairs_are_distinct : pairsSimple := by unfold pairsSimple; decide +kernel

theorem vertex_card : ∀ x, (vertex x).card=3 := by decide +kernel

theorem own_disjoint : ∀ i, Disjoint (vertex (i,false)) (vertex (i,true)) := by decide +kernel

theorem cross_intersect : ∀ x y : Fin 7 × Bool, x.1 ≠ y.1 → (vertex x ∩ vertex y).Nonempty := by
  decide +kernel

def face (b : Choice) : Finset (Finset Points) := univ.image (fun i : Fin 7 => vertex (i,b i))

def fanoFacet (b : Choice) : Prop :=
  ∀ i j : Fin 7, i ≠ j → ((vertex (i,b i)) ∩ (vertex (j,b j))).card=1

instance (b : Choice) : Decidable (fanoFacet b) := inferInstanceAs
  (Decidable (∀ i j : Fin 7, i ≠ j → ((vertex (i,b i)) ∩ (vertex (j,b j))).card=1))

theorem face_fano_iff : ∀ b : Choice, fanoFacet b ↔ b=base ∨ b=exchanged := by
  decide +kernel

theorem swapped_face :
    (face base).image (fun t => t.map (Equiv.swap (0:Points) 1).toEmbedding)=face exchanged := by
  decide +kernel

theorem distinct_facets : face base ≠ face exchanged := by decide +kernel

/-- A local subset of at most three points hitting all seven lines must itself
be a line. This also establishes maximality in any larger ambient alphabet:
intersect its candidate triple with the seven-point support first. -/
theorem local_blocking (a : Finset Points) :
    a.card≤3 → (∀ i : Fin 7, (a ∩ lines i).Nonempty) → a∈face base := by
  revert a
  decide +kernel

theorem local_blocking_exchanged (a : Finset Points) :
    a.card≤3 → (∀ i : Fin 7, (a ∩ vertex (i,exchanged i)).Nonempty) → a∈face exchanged := by
  revert a
  decide +kernel

theorem face_injective : Function.Injective face := by
  intro b c h
  funext i
  have m : vertex (i,b i)∈face c := by rw [←h]; exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  obtain ⟨j,_,hj⟩ := mem_image.mp m
  have eq : (j,c j)=(i,b i) := by
    by_contra hn
    exact pairs_are_distinct _ _ hn hj
  have ij := congrArg Prod.fst eq
  change j=i at ij
  subst j
  exact (congrArg Prod.snd eq).symm

theorem face_card (b : Choice) : (face b).card=7 := by
  unfold face
  rw [card_image_of_injective]
  · simp
  · intro i j h
    by_contra hn
    exact pairs_are_distinct _ _ (fun hh => hn (congrArg Prod.fst hh)) h

theorem face_intersect (b : Choice) (x y : Finset Points) (hx : x∈face b) (hy : y∈face b) :
    (x∩y).Nonempty := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  by_cases h : i=j
  · subst j
    rw [inter_self,←card_pos,vertex_card]
    decide
  · exact cross_intersect (i,b i) (j,b j) h

variable {I : Type*} [DecidableEq I]

def pull (f : Points ↪ I) (a : Finset I) : Finset Points :=
  univ.filter (fun i => f i∈a)

theorem pullback_subset (f : Points ↪ I) (a : Finset I) :
    (pull f a).map f ⊆ a := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
  exact (mem_filter.mp hi).2

theorem pullback_hit (f : Points ↪ I) (a : Finset I) (b : Finset Points)
    (h : (a ∩ b.map f).Nonempty) : (pull f a ∩ b).Nonempty := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨i,hi,rfl⟩ := mem_map.mp (mem_inter.mp hz).2
  exact ⟨i,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hz).1⟩,hi⟩⟩

theorem marked_global_maximal (f : Points ↪ I) (a : Finset I) (size : a.card=3)
    (b : Choice) (mark : b=base ∨ b=exchanged)
    (hit : ∀ i, (a ∩ (vertex (i,b i)).map f).Nonempty) :
    ∃ t∈face b, a=t.map f := by
  have hsmall := card_le_card (pullback_subset f a)
  rw [card_map,size] at hsmall
  have hh (i : Fin 7) := pullback_hit f a _ (hit i)
  have hmem : pull f a∈face b := by
    rcases mark with rfl|rfl
    · exact local_blocking _ hsmall hh
    · exact local_blocking_exchanged _ hsmall hh
  obtain ⟨i,_,he⟩ := mem_image.mp hmem
  have full : (pull f a).card=3 := by rw [←he,vertex_card]
  refine ⟨pull f a,hmem,(eq_of_subset_of_card_le (pullback_subset f a) ?_).symm⟩
  rw [card_map,full,size]

#print axioms marked_global_maximal
#print axioms face_fano_iff
#print axioms local_blocking
#print axioms swapped_face
#print axioms face_intersect
end KneserIntegral.Fano
