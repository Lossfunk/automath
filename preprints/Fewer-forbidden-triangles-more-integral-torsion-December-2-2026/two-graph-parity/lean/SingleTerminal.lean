import SingleHomology

noncomputable section
namespace ExactFull.Single
open SingleOrientation TriangleLocal

variable {G : Type*} [AddCommGroup G]

theorem hom_ext (t : Choice) (f g : H t →+ G)
    (h : ∀ a d k, f (mk t (gen a d k)) = g (mk t (gen a d k))) : f=g := by
  have he : f.comp (mk t) = g.comp (mk t) := gen_ext _ _ h
  apply AddMonoidHom.ext
  intro x
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective (rel t) x
  exact DFunLike.congr_fun he v

def generator (t : Choice) : H t := height (realized t) 0
theorem generator_two (t : Choice) : generator t + generator t=0 :=
  two_height 0 evenConnected (realized t)

def generated (t : Choice) : ZMod 2 →+ H t :=
  ZMod.lift 2 ⟨zmultiplesHom (H t) (generator t),by
    change (2:ℤ) • generator t = 0
    simpa [two_zsmul] using generator_two t⟩

theorem generated_one (t : Choice) : generated t 1 = generator t := by
  have h := ZMod.lift_coe 2 (A := H t) (f := ⟨zmultiplesHom (H t) (generator t),by
    change (2:ℤ) • generator t = 0
    simpa [two_zsmul] using generator_two t⟩) 1
  simpa [generated,zmultiplesHom] using h

theorem primary_two : (1:ZMod 2)+1=0 := by decide +kernel

def detector (t : Choice) (h : good signed t) : H t →+ ZMod 2 :=
  liftLaw t (fromTorsion h 1 primary_two)

theorem detector_generator (t : Choice) (h : good signed t) :
    detector t h (generator t) = 1 := by
  rw [detector,generator,map_height,reconstructed_height]

theorem generated_right (t : Choice) (h : good signed t) :
    (generated t).comp (detector t h) = AddMonoidHom.id (H t) := by
  apply hom_ext
  intro a d k
  have form := local_formula (0 : Idx) evenConnected (realized t)
  have hw := fun i e => form a d i e
  simp only [AddMonoidHom.comp_apply,AddMonoidHom.id_apply,detector,lift_gen]
  have hchosen : mk t (gen a d k) = chosen ((realized t).link a d) k :=
    (pick_extend (fun i => mk t (gen a d i)) k).symm
  rw [hchosen]
  have hi (p : Prop) [Decidable p] :
      generated t (if p then 1 else 0) = if p then height (realized t) 0 else 0 := by
    split <;> simp_all [generated_one,generator]
  fin_cases k <;> simp [chosen,hw,fromTorsion] <;> apply hi

theorem generated_left (t : Choice) (h : good signed t) :
    (detector t h).comp (generated t) = AddMonoidHom.id (ZMod 2) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective x
  change detector t h (generated t (i : ZMod 2)) = (i : ZMod 2)
  have hi : (i : ZMod 2) = i • (1:ZMod 2) := by simp
  rw [hi,map_zsmul,map_zsmul,generated_one,detector_generator]

def cyclic (t : Choice) (h : good signed t) : H t ≃+ ZMod 2 :=
  AddEquiv.ofBijective (detector t h) ⟨
    Function.LeftInverse.injective (g := generated t) (fun x => DFunLike.congr_fun (generated_right t h) x),
    Function.RightInverse.surjective (g := generated t) (fun x => DFunLike.congr_fun (generated_left t h) x)⟩

theorem trivial (t : Choice) (h : ¬ good signed t) : Subsingleton (H t) := by
  have hz := height_vanishes 0 evenConnected (realized t) h
  have eq : AddMonoidHom.id (H t) = 0 := by
    apply hom_ext
    intro a d k
    change mk t (gen a d k)=0
    rw [← pick_extend (fun k => mk t (gen a d k)) k]
    change chosen ((realized t).link a d) k = 0
    have f := fun i e => local_formula (0 : Idx) evenConnected (realized t) a d i e
    fin_cases k <;> simp [chosen,f,hz]
  exact ⟨fun x y => (DFunLike.congr_fun eq x).trans (DFunLike.congr_fun eq y).symm⟩

/-- For at most one forbidden orientation per triangle support on seven labels, the
relative H4 of the loopless partial permutation complex is cyclic of order two
exactly when all supports are present and every four-set sees even forward parity.
In all remaining cases, the group is zero. -/
def actual_cyclic (t : Choice) (h : good signed t) :
    selectedH4 allChecks (family t) (family_valid t) ≃+ ZMod 2 :=
  (actual t).symm.trans (cyclic t h)

theorem actual_trivial (t : Choice) (h : ¬ good signed t) :
    Subsingleton (selectedH4 allChecks (family t) (family_valid t)) :=
  let _ := trivial t h
  (actual t).symm.injective.subsingleton

end ExactFull.Single
#print axioms ExactFull.Single.actual_cyclic
#print axioms ExactFull.Single.actual_trivial
