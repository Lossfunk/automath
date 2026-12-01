import CertifiedCompression

noncomputable section
namespace TriangleCertified
open TriangleLocal

structure NormalData where
  indices : List Nat
  doubleIndices : List Nat
  read : Nat → Chain
  realize : Nat → Chain
  fill : Nat → Chain
  halfRelation : Nat → Chain
  liftTwice : Nat → Chain

namespace NormalData

variable (a : ComplexData) (av : a.Valid) (n : NormalData)

def twice (j : ℕ) : Chain := [(j,2)]
def compressedColumn (m : ℕ) : Chain := applyRaw a.project (a.d m)

structure Valid : Prop where
  readSupport : ∀ j ∈ a.compressed, supported n.indices (n.read j)
  realizeSupport : ∀ j ∈ n.indices, supported a.compressed (n.realize j)
  fillSupport : ∀ j ∈ a.compressed, supported a.degree6 (n.fill j)
  halfSupport : ∀ j ∈ a.degree6, supported n.doubleIndices (n.halfRelation j)
  twiceSupport : ∀ j ∈ n.doubleIndices, supported a.degree6 (n.liftTwice j)
  subset : ∀ j ∈ n.doubleIndices,j ∈ n.indices
  leftInv : ∀ j ∈ n.indices, agrees (applyRaw n.read (n.realize j)) [(j,1)]
  reassemble : ∀ j ∈ a.compressed, agrees (applyRaw n.realize (n.read j) ++
      applyRaw (compressedColumn a) (n.fill j)) [(j,1)]
  boundaries : ∀ j ∈ a.degree6, agrees (applyRaw n.read (compressedColumn a j))
      (applyRaw twice (n.halfRelation j))
  lifts : ∀ j ∈ n.doubleIndices, agrees
      (applyRaw n.read (applyRaw (compressedColumn a) (n.liftTwice j))) (twice j)

variable (nv : n.Valid a)

def normMap : chains a.compressed →+ chains n.indices := onChains _ nv.readSupport
def realMap : chains n.indices →+ chains a.compressed := onChains _ nv.realizeSupport
def twoMap : chains n.doubleIndices →+ chains n.indices :=
  onChains twice (by
    intro j hj x hx
    have h := List.mem_singleton.mp hx
    rw [h]
    exact nv.subset _ hj)

def cD : chains a.degree6 →+ chains a.compressed := (a.p av).comp (a.bd av)

theorem normalize_left (x : chains n.indices) : n.normMap a nv (n.realMap a nv x)=x := by
  apply Subtype.ext
  change ((linMap n.read).comp (linMap n.realize)) x = x.1
  apply column_ext _ (AddMonoidHom.id _) ?_ x.2
  intro k hk
  simp only [AddMonoidHom.comp_apply,lmap_single,one_zsmul,AddMonoidHom.id_apply]
  rw [← lin_raw]
  simpa [lin] using agrees_vec (nv.leftInv k hk)

theorem cD_raw {v : Vec} (s : Chain) (hv : lin s=v) :
    linMap a.project (linMap a.d v)=lin (applyRaw (compressedColumn a) s) := by
  rw [← hv,lin_raw]
  change ((linMap a.project).comp (linMap a.d)) (lin s) = _
  apply column_ext _
  · intro j hj
    simp [lmap_single,compressedColumn,lin_raw]
  · exact ⟨s,fun x h => List.mem_map.mpr ⟨x,h,rfl⟩,rfl⟩

theorem normalized_boundary (x : chains a.degree6) :
    n.normMap a nv (cD a av x) ∈ (n.twoMap a nv).range := by
  refine ⟨onChains _ nv.halfSupport x,Subtype.ext ?_⟩
  change ((linMap twice).comp (linMap n.halfRelation)) x =
      ((linMap n.read).comp ((linMap a.project).comp (linMap a.d))) x
  apply column_ext _ _ ?_ x.2
  intro j hj
  have h := agrees_vec (nv.boundaries j hj)
  simpa [compressedColumn,lin_raw,lmap_single] using h.symm

theorem two_boundary (x : chains n.doubleIndices) :
    n.twoMap a nv x ∈ ((n.normMap a nv).comp (cD a av)).range := by
  refine ⟨onChains _ nv.twiceSupport x,Subtype.ext ?_⟩
  change ((linMap n.read).comp ((linMap a.project).comp ((linMap a.d).comp
    (linMap n.liftTwice)))) x = linMap twice x
  apply column_ext _ _ ?_ x.2
  intro j hj
  have h := agrees_vec (nv.lifts j hj)
  simp only [AddMonoidHom.comp_apply,lmap_single,one_zsmul]
  suffices hc : linMap a.project (linMap a.d (lin (n.liftTwice j))) =
      lin (applyRaw (compressedColumn a) (n.liftTwice j)) by
    rw [hc,← lin_raw]
    exact h
  exact cD_raw _ _ rfl

theorem reconstruct (x : chains a.compressed) :
    x-n.realMap a nv (n.normMap a nv x) ∈ (cD a av).range := by
  refine ⟨onChains _ nv.fillSupport x,Subtype.ext ?_⟩
  change linMap a.project (linMap a.d (linMap n.fill x)) =
    x.1-linMap n.realize (linMap n.read x)
  have h := column_ext (s := a.compressed)
    (((linMap a.project).comp ((linMap a.d).comp (linMap n.fill))) +
      ((linMap n.realize).comp (linMap n.read))) (AddMonoidHom.id _) ?_ x.2
  · change linMap a.project (linMap a.d (linMap n.fill x)) +
      linMap n.realize (linMap n.read x)=x.1 at h
    exact eq_sub_of_add_eq h
  · intro j hj
    simp only [AddMonoidHom.add_apply,AddMonoidHom.comp_apply,AddMonoidHom.id_apply,
      lmap_single,one_zsmul]
    rw [cD_raw a _ rfl,← lin_raw]
    rw [add_comm,← lin_append]
    simpa [lin] using agrees_vec (nv.reassemble j hj)

theorem range_normal :
    ((n.normMap a nv).comp (cD a av)).range=(n.twoMap a nv).range := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact n.normalized_boundary a av nv j
  · rintro ⟨j,rfl⟩
    exact n.two_boundary a av nv j

def normalQuotient := (chains n.indices) ⧸ (n.twoMap a nv).range
noncomputable instance : AddCommGroup (n.normalQuotient a nv) := inferInstanceAs
  (AddCommGroup (chains n.indices ⧸ (n.twoMap a nv).range))

def exactNormal : a.homology av ≃+ n.normalQuotient a nv :=
  (a.compress av).trans
    ((transfer (cD a av) (n.normMap a nv) (n.realMap a nv)
        (n.normalize_left a nv) (n.reconstruct a av nv)).trans
      (QuotientAddGroup.quotientAddEquivOfEq (n.range_normal a av nv)))

end NormalData
end TriangleCertified

#print axioms TriangleCertified.NormalData.exactNormal
