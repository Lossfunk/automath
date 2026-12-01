import SinglePresentation
import UniformCoordinates

noncomputable section
namespace ExactFull.Single
open SingleOrientation TriangleLocal TriangleCertified UniformRestriction
attribute [local irreducible] masks

abbrev Choice := Idx → Option Bool

def family (t : Choice) : List ℕ :=
  (List.ofFn fun a : Idx => a).filterMap fun a => (t a).map (bid a)

theorem bid_in (a : Idx) (d : Bool) : bid a d ∈ board.masks := by
  apply block_mem
  have h : masks.length=70 := by decide +kernel
  exact List.mem_range.mpr (h ▸ blockId_lt a d)

theorem family_valid (t : Choice) : ∀ k ∈ family t, k ∈ board.masks := by
  intro k hk
  obtain ⟨a,_,ha⟩ := List.mem_filterMap.mp hk
  cases ht : t a with
  | none => simp [ht] at ha
  | some d =>
    have he : bid a d = k := by simpa [ht] using ha
    exact he ▸ bid_in a d

def maskIdx (a : Idx) (d : Bool) : Prop :=
  masks.idxOf (bid a d) = blockId a d
instance (a : Idx) (d : Bool) : Decidable (maskIdx a d) :=
  inferInstanceAs (Decidable (_ = _))
theorem checkMaskIdx : ∀ a∈List.range 35,
    decide (maskIdx ⟨a%35,by omega⟩ false ∧ maskIdx ⟨a%35,by omega⟩ true) = true :=
  all_check (by decide +kernel)

theorem bid_inj {a b : Idx} {d e : Bool} (h : bid a d = bid b e) : a=b ∧ d=e := by
  have hi (x : Idx) (d : Bool) : masks.idxOf (bid x d) = blockId x d := by
    have hx := checkMaskIdx x.val (List.mem_range.mpr x.isLt)
    simp only [Nat.mod_eq_of_lt x.isLt,decide_eq_true_eq] at hx
    cases d
    · exact hx.1
    · exact hx.2
  have eq := congrArg masks.idxOf h
  change masks.idxOf (bid a d) = masks.idxOf (bid b e) at eq
  rw [hi,hi] at eq
  simp only [blockId] at eq
  cases d <;> cases e <;> simp at eq
  all_goals first | exact ⟨Fin.ext eq,rfl⟩ | omega

theorem mem_family (t : Choice) (a : Idx) (d : Bool) : bid a d ∈ family t ↔ t a=some d := by
  constructor
  · intro h
    obtain ⟨b,_,hb⟩ := List.mem_filterMap.mp h
    cases he : t b with
    | none => simp [he] at hb
    | some e =>
      have heq : bid b e=bid a d := by simpa [he] using hb
      obtain ⟨rfl,rfl⟩ := bid_inj heq
      exact he
  · intro h
    exact List.mem_filterMap.mpr ⟨a,List.mem_ofFn.mpr ⟨a,rfl⟩,by simp [h]⟩

theorem coord_packed (t : Choice) (a : Idx) (d : Bool) (k : Fin 4) :
    coord (family t) (packed a d k) = decide (t a = some d) := by
  unfold coord
  have hh : packed a d k / 4 = blockId a d := by
    have hk := k.isLt
    unfold packed
    omega
  rw [hh]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,List.contains_iff_mem]
  exact mem_family t a d

def omittedGroup (t : Choice) : AddSubgroup C :=
  (forget (coord (family t)) ExactFull.a.compressed).ker

def rel (t : Choice) : AddSubgroup C := boundary.range ⊔ omittedGroup t
abbrev H (t : Choice) := C ⧸ rel t
def mk (t : Choice) : C →+ H t := QuotientAddGroup.mk' (rel t)

def oldMk : C →+ C ⧸ boundary.range := QuotientAddGroup.mk' boundary.range

theorem old_comp (x : C) :
    ExactFull.a.compress valid
      (QuotientAddGroup.mk' (ExactFull.a.bd valid).range (ExactFull.a.incl valid x)) = oldMk x := by
  change descendMap (ExactFull.a.bd valid) (ExactFull.a.p valid) (ExactFull.a.incl valid x) = _
  change oldMk (ExactFull.a.p valid (ExactFull.a.incl valid x)) = oldMk x
  rw [ExactFull.a.pi]

theorem image_rel (t : Choice) : (rel t).map oldMk = (omittedGroup t).map oldMk := by
  rw [rel,AddSubgroup.map_sup]
  have h : boundary.range.map oldMk = ⊥ := by
    apply bot_unique
    rintro _ ⟨x,hx,rfl⟩
    exact (QuotientAddGroup.eq_zero_iff x).mpr hx
  rw [h,bot_sup_eq]

def actual (t : Choice) : H t ≃+ selectedH4 allChecks (family t) (family_valid t) := by
  let e := uniformFamily (family t) (family_valid t) allChecks (ExactFull.a.compress valid)
  have h :
    ((omittedGroup t).map
      ((QuotientAddGroup.mk' (ExactFull.a.bd valid).range).comp (ExactFull.a.incl valid))).map
        (ExactFull.a.compress valid).toAddMonoidHom = (omittedGroup t).map oldMk := by
    rw [AddSubgroup.map_map]
    congr 1
    ext x
    exact old_comp x
  exact ((QuotientAddGroup.quotientQuotientEquivQuotient _ _ (le_sup_left :
    boundary.range ≤ rel t)).symm.trans (QuotientAddGroup.quotientAddEquivOfEq
      (image_rel t))).trans (h ▸ e)

variable {G : Type*} [AddCommGroup G]

theorem eval_omit_iff (t : Choice) (z : Idx → Bool → Fin 4 → G) :
    (∀ x ∈ omittedGroup t, coordEval z x = 0) ↔
      ∀ a d k, t a ≠ some d → z a d k=0 := by
  constructor
  · intro h a d k hm
    rw [← eval_gen z]
    apply h
    rw [omittedGroup,forget_ker]
    exact ⟨[(packed a d k,1)], by
      simp only [supported,List.mem_singleton]
      intro w hw
      subst w
      exact List.mem_filter.mpr ⟨(isCompressed _).mpr (packed_lt a d k),by
        rw [coord_packed]
        simp [hm]⟩,by simp [lin,gen,basis]⟩
  · intro h x hx
    rw [omittedGroup,forget_ker] at hx
    change rawEval (fun i => z (unA i) (unD i) (unK i)) x.1 = 0
    apply column_ext _ 0 ?_ hx
    intro i hi
    obtain ⟨hbase,hn⟩ := List.mem_filter.mp hi
    have hp := pack_inverse i ((isCompressed i).mp hbase)
    rw [← hp,coord_packed] at hn
    simp only [Bool.not_eq_true',decide_eq_false_iff_not] at hn
    rw [at_single,one_zsmul,h _ _ _ hn]
    rfl

theorem eval_rel (t : Choice) (X : RestrictedLaw signed t G) : rel t ≤ (coordEval (fun a d =>
    chosen (X.link a d))).ker := by
  apply sup_le
  · intro x hx
    obtain ⟨y,rfl⟩ := hx
    apply (boundary_iff _).mpr ?_ y
    intro a i d e
    rw [law_extend_v,law_extend_v]
    exact X.crossLaw a i d e
  · apply (eval_omit_iff t _).mpr
    intro a d k h
    rw [X.omitted a d h,pick_extend]

def liftLaw (t : Choice) (X : RestrictedLaw signed t G) : H t →+ G :=
  QuotientAddGroup.lift (rel t) (coordEval (fun a d => chosen (X.link a d))) (eval_rel t X)

theorem lift_gen (t : Choice) (X : RestrictedLaw signed t G) (a d k) :
    liftLaw t X (mk t (gen a d k)) = chosen (X.link a d) k :=
  by rw [mk,QuotientAddGroup.mk'_apply,liftLaw,QuotientAddGroup.lift_mk,eval_gen]

def realized (t : Choice) : RestrictedLaw signed t (H t) where
  link a d := extendV (fun k => mk t (gen a d k))
  omitted a d h := by
    have hzero : ∀ x ∈ omittedGroup t,
        coordEval (fun a d k => mk t (gen a d k)) x = 0 := by
      have he : coordEval (fun a d k => mk t (gen a d k)) = mk t :=
        gen_ext _ _ (eval_gen _)
      rw [he]
      intro x hx
      exact (QuotientAddGroup.eq_zero_iff x).mpr ((le_sup_right : omittedGroup t ≤ rel t) hx)
    simp only [(eval_omit_iff t _).mp hzero a d _ h]
  crossLaw := by
    apply (boundary_iff _).mp
    have he : coordEval (fun a d k => mk t (gen a d k)) = mk t :=
      gen_ext _ _ (eval_gen _)
    rw [he]
    intro y
    exact (QuotientAddGroup.eq_zero_iff _).mpr ((le_sup_left : boundary.range ≤ rel t) ⟨y,rfl⟩)

theorem map_height (t : Choice) (X : RestrictedLaw signed t G) :
    liftLaw t X (height (realized t) 0) = height X 0 := by
  cases h : t 0 with
  | none => simp [height,h]
  | some d =>
    cases hg : signed.gauge 0 <;>
      simp [height,h,phase,hg,realized,extendV,lift_gen,banner_formula,allv,chosen]

end ExactFull.Single
#print axioms ExactFull.Single.actual
#print axioms ExactFull.Single.realized
