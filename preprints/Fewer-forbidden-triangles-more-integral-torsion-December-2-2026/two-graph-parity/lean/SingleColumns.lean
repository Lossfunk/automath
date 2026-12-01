import SingleBoard
import UniformFamily
import ExactFullChecks
set_option maxRecDepth 50000
set_option maxHeartbeats 0

noncomputable section
namespace ExactFull.Single
open SingleOrientation TriangleLocal TriangleCertified
attribute [local irreducible] compressedFast masks

def blockId (a : Idx) (d : Bool) : ℕ := 2*a.val + d.toNat
def bid (a : Idx) (d : Bool) : ℕ := board.block (blockId a d)
def packed (a : Idx) (d : Bool) (k : Fin 4) : ℕ := 4*blockId a d + k.val

theorem blockId_lt (a : Idx) (d : Bool) : blockId a d < 70 := by
  have h := a.isLt
  cases d <;> simp [blockId] <;> omega

theorem packed_lt (a : Idx) (d : Bool) (i : Fin 4) : packed a d i < 280 := by
  have h := blockId_lt a d
  have hi := i.isLt
  unfold packed
  omega

theorem isCompressed (j : ℕ) : j∈ExactFull.a.compressed ↔ j<280 := by
  change j ∈ List.range (4 * masks.length) ↔ _
  have h : masks.length = 70 := by decide +kernel
  rw [h,List.mem_range]

def vCoeff (i : Fin 4) (e : Bool) : List (Fin 4 × ℤ) :=
  if i=0 then (if e then [(1,1)] else [(0,1)]) else
  if i=1 then (if e then [(0,-1),(1,-1),(2,-1)] else [(2,1)]) else
  if i=2 then (if e then [(0,1),(1,1),(3,-1)] else [(3,1)]) else
              (if e then [(1,-1),(2,1),(3,1)] else [(0,-1),(2,-1),(3,-1)])

def vChain (a : Idx) (d : Bool) (i : Fin 4) (e : Bool) : Chain :=
  (vCoeff i e).map fun (k,v) => (packed a d k,v)

def pairMask (a : Idx) (i : Fin 4) (d e : Bool) : ℕ :=
  bid a d ||| bid (neigh a i) e

def expected (a : Idx) (i : Fin 4) (d e : Bool) : Chain :=
   vChain a d i e ++ scale (-1) (vChain (neigh a i) e (revslot a i) d)

def PairOK (a : Idx) (i : Fin 4) (d e : Bool) : Prop :=
  let p := pairMask a i d e
  agrees (compressedFast p) (expected a i d e) ∨
    agrees (compressedFast p) (scale (-1) (expected a i d e))

instance (a : Idx) (i : Fin 4) (d e : Bool) : Decidable (PairOK a i d e) :=
  inferInstanceAs (Decidable (_ ∨ _))

def checkPairRow (a : ℕ) : Bool :=
  (List.range 4).all fun i =>
    ([(false,false),(false,true),(true,false),(true,true)] : List (Bool×Bool)).all fun (d,e) =>
      decide (PairOK ⟨a%35,by omega⟩ ⟨i%4,by omega⟩ d e)

theorem pairChecks : ∀ a ∈ List.range 35, checkPairRow a=true := all_check (by decide +kernel)

theorem pair_ok (a : Idx) (i : Fin 4) (d e : Bool) : PairOK a i d e := by
  have h := List.all_eq_true.mp (pairChecks a.val (List.mem_range.mpr a.isLt))
    i.val (List.mem_range.mpr i.isLt)
  simp only [Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt i.isLt] at h
  have hh := List.all_eq_true.mp h (d,e) (by cases d <;> cases e <;> decide)
  simpa only [decide_eq_true_eq] using hh

def pairIndex : List (Idx × Fin 4 × Bool × Bool) :=
  (List.ofFn fun a : Idx => a).flatMap fun a =>
    (List.ofFn fun i : Fin 4 => i).flatMap fun i =>
      [(a,i,false,false),(a,i,false,true),(a,i,true,false),(a,i,true,true)]

def pairKeys : List ℕ := pairIndex.map fun (a,i,d,e) => pairMask a i d e

theorem pair_index_mem (a : Idx) (i : Fin 4) (d e : Bool) : (a,i,d,e) ∈ pairIndex := by
  apply List.mem_flatMap.mpr
  refine ⟨a, List.mem_ofFn.mpr ⟨a,rfl⟩, List.mem_flatMap.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩⟩
  cases d <;> cases e <;> simp

-- The degree-six chain atlas is larger than this 280-key sparse list: certify
-- every index that's not a pair contributes a zero compressed column.
def checkCoverage (j : ℕ) : Bool :=
  (board.cells Board.local6 j).all fun m => (compressedFast m).isEmpty || pairKeys.contains m

theorem coverageChecked : ∀ j ∈ List.range 70, checkCoverage j=true := all_check (by decide +kernel)

theorem pair_coverage (m : ℕ) (hm : m ∈ ExactFull.a.degree6) :
    compressedFast m = [] ∨ ∃ a i d e, pairMask a i d e = m := by
  obtain ⟨j,hj,hj'⟩ := List.mem_flatMap.mp hm
  have h70 : masks.length = 70 := by decide +kernel
  change j ∈ List.range masks.length at hj
  rw [h70] at hj
  have h := List.all_eq_true.mp (coverageChecked j hj) m hj'
  rw [Bool.or_eq_true] at h
  rcases h with h|h
  · exact .inl (List.isEmpty_iff.mp h)
  · obtain ⟨⟨a,i,d,e⟩,_,he⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
    exact .inr ⟨a,i,d,e,he⟩

-- Every pair is an actual six-edge face. Check without searching the full atlas,
-- using its direct representation as the extension by a residual triangle.
def pairPlace (a : Idx) (i : Fin 4) (d e : Bool) : Prop :=
  TriangleCycle.extMask (bid a d)
    (forbidden[2*i.val + e.toNat]!) = pairMask a i d e

instance (a : Idx) (i : Fin 4) (d e : Bool) : Decidable (pairPlace a i d e) :=
  inferInstanceAs (Decidable (_ = _))

def checkPairPlace (a : ℕ) : Bool :=
  (List.range 4).all fun i =>
    ([(false,false),(false,true),(true,false),(true,true)] : List (Bool×Bool)).all fun (d,e) =>
      decide (pairPlace ⟨a%35,by omega⟩ ⟨i%4,by omega⟩ d e)

theorem placeChecks : ∀ a ∈ List.range 35, checkPairPlace a=true := all_check (by decide +kernel)

theorem pair_mem (a : Idx) (i : Fin 4) (d e : Bool) : pairMask a i d e ∈ ExactFull.a.degree6 := by
  have h := List.all_eq_true.mp (placeChecks a.val (List.mem_range.mpr a.isLt))
    i.val (List.mem_range.mpr i.isLt)
  simp only [Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt i.isLt] at h
  have hp : pairPlace a i d e := by
    have hh := List.all_eq_true.mp h (d,e) (by cases d <;> cases e <;> decide)
    simpa only [decide_eq_true_eq] using hh
  change _ = _ at hp
  rw [← hp]
  apply List.mem_flatMap.mpr
  have h70 : masks.length=70 := by decide +kernel
  refine ⟨blockId a d, List.mem_range.mpr (h70 ▸ blockId_lt a d), List.mem_map.mpr ⟨_,?_,rfl⟩⟩
  apply List.mem_append_right
  have hh : 2*i.val + e.toNat < forbidden.length := by
    have hi := i.isLt
    have hlen : forbidden.length=8 := by decide +kernel
    rw [hlen]
    cases e <;> simp <;> omega
  rw [getElem!_pos forbidden (2 * i.val + e.toNat) hh]
  exact List.getElem_mem _

end ExactFull.Single
#print axioms ExactFull.Single.pair_ok
#print axioms ExactFull.Single.pair_coverage
#print axioms ExactFull.Single.pair_mem
