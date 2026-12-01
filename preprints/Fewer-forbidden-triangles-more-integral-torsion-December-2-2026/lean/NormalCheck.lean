import KernelAgrees

namespace TriangleCertified
open TriangleLocal

def tagCheck (b : Board) (x : (ℕ×ℕ)×ℕ) : Prop :=
  x.1.1 ∈ b.positions ∧ x.1.2 ∈ Board.local6 ∧
    TriangleCycle.extMask (b.block x.1.1) x.1.2=x.2

instance (b : Board) (x : (ℕ×ℕ)×ℕ) : Decidable (tagCheck b x) := by
  unfold tagCheck
  infer_instance

def supportedB (indices : List Nat) (c : Chain) : Bool :=
  c.all fun a => indices.contains a.1

theorem supportedB_spec (indices : List ℕ) (c : Chain) (h : supportedB indices c=true) :
    supported indices c := by
  intro x hx
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h x hx)

def checkIndex (n : NormalData) (f : ℕ→Chain) (src : List Nat) (j : ℕ) : Bool :=
  supportedB n.indices (n.read j) && supportedB src (n.fill j) &&
  decide (agrees (applyRaw n.realize (n.read j) ++ applyRaw f (n.fill j)) [(j,1)])

def checkOutput (b : Board) (n : NormalData) (j : ℕ) : Bool :=
  supportedB b.baseCoords (n.realize j) &&
    decide (agrees (applyRaw n.read (n.realize j)) [(j,1)])

def checkTwice (n : NormalData) (f : ℕ→Chain) (src : List Nat) (j : ℕ) : Bool :=
  n.indices.contains j && supportedB src (n.liftTwice j) &&
  decide (agrees (applyRaw n.read (applyRaw f (n.liftTwice j))) (NormalData.twice j))

def checkColumn (n : NormalData) (f : ℕ→Chain) (j : ℕ) : Bool :=
  supportedB n.doubleIndices (n.halfRelation j) &&
  decide (agrees (applyRaw n.read (f j)) (applyRaw NormalData.twice (n.halfRelation j)))

namespace Board
variable (b : Board) (n : NormalData) (f : ℕ→Chain)
  (hc : ∀ j ∈ b.positions, coreCheck b f j=true)

include hc in
theorem applyFast_eq (u : Chain) (hu : supported b.degree6 u) :
    lin (applyRaw (NormalData.compressedColumn b.complex) u)=lin (applyRaw f u) := by
  simp only [lin_raw]
  apply column_ext _ _ ?_ (show lin u ∈ chains b.degree6 from ⟨u,hu,rfl⟩)
  intro j hj
  simp only [lmap_single,one_zsmul]
  exact agrees_vec (b.equiv_compressed f hc j hj)

theorem tag_legal {src : List ((ℕ×ℕ)×ℕ)} (ht : ∀ p ∈ src,tagCheck b p)
    (i : ℕ) (hi : i∈src.map Prod.snd) : i∈b.degree6 := by
  obtain ⟨⟨⟨j,q⟩,m⟩,hm,rfl⟩ := List.mem_map.mp hi
  obtain ⟨hj,hq,he⟩ := ht ((j,q),m) hm
  exact List.mem_flatMap.mpr ⟨j,hj,List.mem_map.mpr ⟨q,hq,he⟩⟩

def validNormal {src : List ((ℕ×ℕ)×ℕ)}
    (ht : ∀ p ∈ src, tagCheck b p)
    (hi : ∀ j ∈ b.baseCoords, checkIndex n f (src.map Prod.snd) j=true)
    (ho : ∀ j ∈ n.indices, checkOutput b n j=true)
    (hw : ∀ j ∈ n.doubleIndices, checkTwice n f (src.map Prod.snd) j=true)
    (hd : ∀ j ∈ b.degree6, checkColumn n f j=true) :
    n.Valid b.complex := by
  have is (j : ℕ) (hj : j∈b.baseCoords) := hi j hj
  have ts (j : ℕ) (hj : j∈n.doubleIndices) := hw j hj
  have os (j : ℕ) (hj : j∈n.indices) := ho j hj
  have cs (j : ℕ) (hj : j∈b.degree6) := hd j hj
  simp only [checkIndex,Bool.and_eq_true,decide_eq_true_eq] at is
  simp only [checkTwice,Bool.and_eq_true,decide_eq_true_eq] at ts
  simp only [checkOutput,Bool.and_eq_true,decide_eq_true_eq] at os
  simp only [checkColumn,Bool.and_eq_true,decide_eq_true_eq] at cs
  have hs (u : Chain) (h : supportedB (src.map Prod.snd) u=true) : supported b.degree6 u :=
    fun x hx => b.tag_legal ht _ (supportedB_spec _ _ h x hx)
  refine
    { readSupport := fun j hj => supportedB_spec _ _ (is j hj).1.1
      realizeSupport := ?_
      fillSupport := fun j hj => hs _ (is j hj).1.2
      halfSupport := ?_
      twiceSupport := fun j hj => hs _ (ts j hj).1.2
      subset := fun j hj => List.contains_iff_mem.mp (ts j hj).1.1
      leftInv := ?_
      reassemble := ?_
      boundaries := ?_
      lifts := ?_ }
  · intro j hj
    exact supportedB_spec _ _ (os j hj).1
  · intro j hj
    exact supportedB_spec _ _ (cs j hj).1
  · intro j hj
    exact (os j hj).2
  · intro j hj
    apply agrees_of_lin
    rw [lin_append,b.applyFast_eq f hc _ (hs _ (is j hj).1.2),← lin_append]
    exact agrees_vec (is j hj).2
  · intro j hj
    apply agrees_of_lin
    rw [lin_raw,agrees_vec (b.equiv_compressed f hc j hj),← lin_raw]
    exact agrees_vec (cs j hj).2
  · intro j hj
    apply agrees_of_lin
    rw [lin_raw,b.applyFast_eq f hc _ (hs _ (ts j hj).1.2),← lin_raw]
    exact agrees_vec (ts j hj).2

end Board
end TriangleCertified
