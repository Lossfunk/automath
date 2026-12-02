import FiniteConeComparison

namespace KneserIntegral.SquareZero.Complex
variable {R M N : Type*} [Ring R]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable (d : Complex R M) (e : Complex R N)
variable (f : M →ₗ[R] N) (hf : ∀ x, e.d (f x)=f (d.d x))

def coneIn : e.Homology →ₗ[R] (cone d e f hf).Homology :=
  homologyMap (LinearMap.inr R M N) (fun x => by
    change (-d.d 0,f 0+e.d x)=(0,e.d x)
    simp)

def coneOutCycles : (cone d e f hf).cycles →ₗ[R] d.cycles where
  toFun x := ⟨x.val.1,neg_eq_zero.mp (congrArg Prod.fst (x.property : (cone d e f hf).d x.val=0))⟩
  map_add' x y := by apply Subtype.ext; rfl
  map_smul' c x := by apply Subtype.ext; rfl

theorem coneOut_boundaries :
    (cone d e f hf).boundaries ≤ d.boundaries.comap (coneOutCycles d e f hf) := by
  rintro _ ⟨b,rfl⟩
  refine ⟨-b.1,Subtype.ext ?_⟩
  exact map_neg d.d b.1

def coneOut : (cone d e f hf).Homology →ₗ[R] d.Homology :=
  (cone d e f hf).boundaries.mapQ d.boundaries (coneOutCycles d e f hf)
    (coneOut_boundaries d e f hf)

abbrev q (a : Complex R M) (x : a.cycles) : a.Homology := Submodule.Quotient.mk x

theorem coneIn_mk (x : e.cycles) :
    coneIn d e f hf (q e x) =
      q (cone d e f hf) ⟨(0,x.val),by change (-d.d 0, f 0+e.d x.val)=(0,0); simp [show e.d x.val=0 from x.property]⟩ := rfl

theorem coneOut_mk (x : (cone d e f hf).cycles) :
    coneOut d e f hf (q (cone d e f hf) x) = q d (coneOutCycles d e f hf x) := rfl

theorem quotient_zero_iff (a : Complex R M) (x : a.cycles) :
    q a x = 0 ↔ ∃ b, a.d b=x.val := by
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,congrArg Subtype.val hb⟩
  · rintro ⟨b,hb⟩
    exact ⟨b,Subtype.ext hb⟩

theorem quotient_eq_iff (a : Complex R M) (x y : a.cycles) :
    q a x = q a y ↔ ∃ b, a.d b=x.val-y.val := by
  rw [Submodule.Quotient.eq]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,congrArg Subtype.val hb⟩
  · rintro ⟨b,hb⟩
    exact ⟨b,Subtype.ext hb⟩

theorem exact_in_out (x : (cone d e f hf).Homology) :
    coneOut d e f hf x=0 ↔ ∃ y, coneIn d e f hf y=x := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective (cone d e f hf).boundaries x
  constructor
  · intro hz
    obtain ⟨a,ha⟩ := (quotient_zero_iff d _).mp hz
    change d.d a=z.val.1 at ha
    have hh : f z.val.1+e.d z.val.2=0 :=
      congrArg Prod.snd (z.property : (cone d e f hf).d z.val=0)
    have hy : e.d (z.val.2+f a)=0 := by
      simpa [map_add,hf,ha,add_comm] using hh
    refine ⟨q e ⟨z.val.2+f a,hy⟩,?_⟩
    rw [coneIn_mk]
    apply (quotient_eq_iff _ _ _).mpr
    refine ⟨(a,0),?_⟩
    change (-d.d a,f a+e.d 0)=(0-z.val.1,z.val.2+f a-z.val.2)
    rw [ha,map_zero,zero_sub,add_zero,add_sub_cancel_left]
  · rintro ⟨y,hy⟩
    obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective e.boundaries y
    rw [← hy,coneIn_mk,coneOut_mk]
    exact (quotient_zero_iff _ _).mpr ⟨0,map_zero _⟩

theorem exact_out_delta (x : d.Homology) :
    homologyMap f hf x=0 ↔ ∃ y, coneOut d e f hf y=x := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective d.boundaries x
  constructor
  · intro hz
    obtain ⟨b,hb⟩ := (quotient_zero_iff e _).mp hz
    change e.d b=f z.val at hb
    let w : (cone d e f hf).cycles := ⟨(z.val,-b),by
      change (-d.d z.val,f z.val+e.d (-b))=(0,0)
      simp [show d.d z.val=0 from z.property,hb]⟩
    exact ⟨q _ w,by rw [coneOut_mk]; congr 1⟩
  · rintro ⟨y,hy⟩
    obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective (cone d e f hf).boundaries y
    rw [← hy,coneOut_mk,homologyMap_mk]
    have h : f w.val.1+e.d w.val.2=0 :=
      congrArg Prod.snd (w.property : (cone d e f hf).d w.val=0)
    exact (quotient_zero_iff e _).mpr ⟨-w.val.2,by
      change e.d (-w.val.2)=f w.val.1
      rw [map_neg]
      exact neg_eq_of_add_eq_zero_right (by simpa only [add_comm] using h)⟩

theorem exact_delta_in (x : e.Homology) :
    coneIn d e f hf x=0 ↔ ∃ y, homologyMap f hf y=x := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective e.boundaries x
  constructor
  · intro hz
    obtain ⟨⟨a,b⟩,hab⟩ := (quotient_zero_iff _ _).mp hz
    have ha : d.d a=0 := neg_eq_zero.mp (congrArg Prod.fst hab)
    have hb : f a+e.d b=z.val := congrArg Prod.snd hab
    refine ⟨q d ⟨a,ha⟩,?_⟩
    rw [homologyMap_mk]
    apply (quotient_eq_iff _ _ _).mpr
    refine ⟨-b,?_⟩
    change e.d (-b)=f a-z.val
    rw [map_neg,← hb]; abel
  · rintro ⟨y,hy⟩
    obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective d.boundaries y
    rw [← hy,homologyMap_mk,coneIn_mk]
    apply (quotient_zero_iff _ _).mpr
    exact ⟨(w.val,0),by simp [cone_d,show d.d w.val=0 from w.property,cyclesMap]⟩

end KneserIntegral.SquareZero.Complex
#print axioms KneserIntegral.SquareZero.Complex.exact_in_out
#print axioms KneserIntegral.SquareZero.Complex.exact_out_delta
#print axioms KneserIntegral.SquareZero.Complex.exact_delta_in
