import SingleColumns
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace ExactFull.Single
open SingleOrientation TriangleLocal TriangleCertified UniformRestriction
attribute [local irreducible] compressedFast masks
abbrev C := chains ExactFull.a.compressed
abbrev D := chains ExactFull.a.degree6
def valid : ExactFull.a.Valid := validity allChecks
def boundary : D →+ C := (ExactFull.a.p valid).comp (ExactFull.a.bd valid)
def basis (L : List ℕ) (i : ℕ) (hi : i∈L) : chains L :=
  ⟨Finsupp.single i 1, ⟨[(i,1)],by simpa [supported],by simp [lin]⟩⟩
def gen (a : Idx) (d : Bool) (k : Fin 4) : C :=
  basis ExactFull.a.compressed (packed a d k) ((isCompressed _).mpr (packed_lt a d k))

def unA (i : ℕ) : Idx := ⟨(i/8)%35,by omega⟩
def unD (i : ℕ) : Bool := decide (i%8 ≥ 4)
def unK (i : ℕ) : Fin 4 := ⟨i%4,by omega⟩

theorem pack_inverse (i : ℕ) (hi : i<280) : packed (unA i) (unD i) (unK i) = i := by
  unfold packed blockId unA unD unK
  by_cases h : 4 ≤ i%8 <;> simp [h] <;> omega

theorem unpack_A (a : Idx) (d : Bool) (k : Fin 4) :
    unA (packed a d k) = a := by
  apply Fin.ext
  have ha := a.isLt
  have hk := k.isLt
  cases d <;> simp [unA,packed,blockId] <;> omega

theorem unpack_D (a : Idx) (d : Bool) (k : Fin 4) :
    unD (packed a d k) = d := by
  have hk := k.isLt
  cases d <;> simp [unD,packed,blockId] <;> omega

theorem unpack_K (a : Idx) (d : Bool) (k : Fin 4) :
    unK (packed a d k) = k := by
  apply Fin.ext
  have hk := k.isLt
  cases d <;> simp [unK,packed,blockId]

variable {G : Type*} [AddCommGroup G]

theorem basis_ext (L : List ℕ) (f g : chains L →+ G)
    (h : ∀ i hi, f (basis L i hi)=g (basis L i hi)) : f=g := by
  ext v
  obtain ⟨raw,hs,he⟩ := v.property
  have hv : (⟨lin raw,⟨raw,hs,rfl⟩⟩ : chains L) = v := Subtype.ext he
  rw [← hv]
  clear v he hv
  induction raw with
  | nil => exact (map_zero f).trans (map_zero g).symm
  | cons q raw ih =>
    obtain ⟨i,k⟩ := q
    have hi : i∈L := hs (i,k) (by simp)
    have hr : supported L raw := fun x hx => hs x (by simp [hx])
    let u : chains L := ⟨lin raw,⟨raw,hr,rfl⟩⟩
    let b := basis L i hi
    have hx : (⟨lin ((i,k)::raw),⟨_,hs,rfl⟩⟩ : chains L) = k • b + u := by
      apply Subtype.ext
      change Finsupp.single i k + lin raw = (chains L).subtype (k • b + u)
      rw [map_add,map_zsmul]
      change Finsupp.single i k + lin raw = k • Finsupp.single i 1 + lin raw
      rw [Finsupp.smul_single]
      simp
    rw [hx,map_add,map_add,map_zsmul,map_zsmul,h i hi,ih hr]

theorem gen_ext (f g : C →+ G)
    (h : ∀ a d i, f (gen a d i)=g (gen a d i)) : f=g := by
  apply basis_ext
  intro i hi
  have he : gen (unA i) (unD i) (unK i) = basis _ i hi :=
    Subtype.ext (congrArg (fun j => Finsupp.single j (1:ℤ)) (pack_inverse i ((isCompressed i).mp hi)))
  simpa only [he] using h (unA i) (unD i) (unK i)

def rawEval (z : ℕ → G) : Vec →+ G :=
  Finsupp.liftAddHom fun i =>
    { toFun := fun n => n • z i, map_zero' := zero_zsmul _, map_add' := fun a b => add_zsmul (z i) a b }

theorem at_single (z : ℕ → G) (i : ℕ) (n : ℤ) :
    rawEval z (Finsupp.single i n) = n • z i := by
  rw [rawEval,Finsupp.liftAddHom_apply_single]
  rfl

def coordEval (z : Idx → Bool → Fin 4 → G) : C →+ G :=
  (rawEval fun i => z (unA i) (unD i) (unK i)).comp (chains ExactFull.a.compressed).subtype

theorem eval_gen (z : Idx → Bool → Fin 4 → G) (a : Idx) (d : Bool) (k : Fin 4) :
    coordEval z (gen a d k) = z a d k := by
  change rawEval (fun j => z (unA j) (unD j) (unK j)) (Finsupp.single (packed a d k) 1)=_
  rw [at_single,unpack_A,unpack_D,unpack_K,one_zsmul]

theorem rawEval_boundary (z : ℕ→G) (s : ℕ) (hs : s∈ExactFull.a.degree6) :
    rawEval z (boundary (basis _ s hs) : Vec) = rawEval z (lin (compressedFast s)) := by
  congr 1
  have h := agrees_vec (board.equiv_compressed compressedFast allChecks s hs)
  rw [← h,NormalData.compressedColumn,lin_raw]
  change linMap ExactFull.a.project (linMap ExactFull.a.d (Finsupp.single s 1)) = _
  rw [lmap_single,one_zsmul]

theorem rawEval_v (z : Idx → Bool → Fin 4 → G) (a : Idx) (d : Bool) (i : Fin 4) (e : Bool) :
    rawEval (fun j => z (unA j) (unD j) (unK j)) (lin (vChain a d i e)) =
      (extendV (z a d)).v i e := by
  fin_cases i <;> cases e <;>
    simp [vChain,vCoeff,lin,at_single,unpack_A,unpack_D,unpack_K,extendV,allv] <;> abel

theorem expected_eval (z : Idx → Bool → Fin 4 → G) (a : Idx) (i : Fin 4) (d e : Bool) :
    rawEval (fun j => z (unA j) (unD j) (unK j)) (lin (expected a i d e)) =
      (extendV (z a d)).v i e - (extendV (z (neigh a i) e)).v (revslot a i) d := by
  rw [expected,lin_append,lin_scale,map_add,map_zsmul,neg_one_zsmul,← sub_eq_add_neg,rawEval_v,rawEval_v]

theorem boundary_iff (z : Idx → Bool → Fin 4 → G) :
    (∀ x, coordEval z (boundary x)=0) ↔
      ∀ a i d e, (extendV (z a d)).v i e =
        (extendV (z (neigh a i) e)).v (revslot a i) d := by
  constructor
  · intro h a i d e
    have hh := h (basis _ _ (pair_mem a i d e))
    change rawEval _ (boundary (basis _ _ (pair_mem a i d e)) : Vec) = 0 at hh
    rw [rawEval_boundary] at hh
    rcases pair_ok a i d e with hp | hp
    · rwa [agrees_vec hp,expected_eval,sub_eq_zero] at hh
    · rwa [agrees_vec hp,lin_scale,map_zsmul,neg_one_zsmul,neg_eq_zero,expected_eval,sub_eq_zero] at hh
  · intro h
    have he : (coordEval z).comp boundary = 0 := by
      apply basis_ext
      intro s hs
      change rawEval _ (boundary (basis _ s hs) : Vec) = 0
      rw [rawEval_boundary]
      rcases pair_coverage s hs with hz | ⟨a,i,d,e,rfl⟩
      · simp [hz,lin]
      · rcases pair_ok a i d e with hp | hp
        · rw [agrees_vec hp,expected_eval,h,sub_self]
        · rw [agrees_vec hp,lin_scale,map_zsmul,expected_eval,h,sub_self,zsmul_zero]
    intro x
    exact DFunLike.congr_fun he x

end ExactFull.Single
#print axioms ExactFull.Single.boundary_iff
