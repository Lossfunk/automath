import MatrixPeeling

namespace KneserIntegral.HeightHomology
open SquareZero
open scoped BigOperators
variable {J K : Type*}
variable (height : J → ℕ)

def cut (n : ℕ) : (J → ℤ) →ₗ[ℤ] (J → ℤ) where
  toFun x a := if height a=n then x a else 0
  map_add' _ _ := by funext a; by_cases h : height a=n <;> simp [h]
  map_smul' _ _ := by funext a; by_cases h : height a=n <;> simp [h]

def On (n : ℕ) (x : J → ℤ) : Prop := ∀ a, height a≠n → x a=0
theorem cut_on (n : ℕ) (x : J → ℤ) : On height n (cut height n x) :=
  fun _ h => if_neg h
theorem cut_fix (n : ℕ) (x : J → ℤ) (h : On height n x) : cut height n x=x := by
  funext a
  by_cases ha : height a=n
  · exact if_pos ha
  · exact (if_neg ha).trans (h a ha).symm

variable (D : Complex ℤ (J → ℤ))
def gradeCycles (n : ℕ) : Submodule ℤ D.cycles where
  carrier := {x | On height n x.val}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy a ha => by
    change _ + _ = (0:ℤ)
    rw [hx a ha,hy a ha,add_zero]
  smul_mem' := fun c {_} hx a ha => by
    change c • _ = (0:ℤ)
    rw [hx a ha,smul_zero]

def grade (n : ℕ) : Submodule ℤ D.Homology :=
  (gradeCycles height D n).map D.boundaries.mkQ

section Cut
variable [Fintype J] [Fintype K]
variable (A : Matrix J J ℤ)
variable (entry : ∀ (x : J → ℤ) a, D.d x a=∑ b : J,A a b*x b)
variable (drop : ∀ a b, A a b≠0 → height a+1=height b)

include entry drop in
theorem cut_d (n : ℕ) (x : J → ℤ) : cut height n (D.d x) = D.d (cut height (n+1) x) := by
  funext a
  change (if height a=n then D.d x a else 0) = _
  rw [entry,entry,Finset.ite_sum_zero]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : A a b=0
  · simp [h]
  · have hc := drop a b h
    have eq : height a=n ↔ height b=n+1 := by omega
    change (if height a=n then A a b*x b else 0) =
      A a b*(if height b=n+1 then x b else 0)
    simp only [eq]
    split <;> simp

include entry drop in
theorem cut_cycles (n : ℕ) (x : D.cycles) : D.d (cut height n x.val)=0 := by
  rcases n with _|n
  · funext a
    rw [entry]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : height b=0
    · have hz : A a b=0 := by by_contra ha; have := drop a b ha; omega
      simp [hz]
    · simp [cut_on height 0 _ b hb]
  · rw [← cut_d height D A entry drop n,x.property,map_zero]

include entry drop in
theorem homogeneous_boundary (n : ℕ) (x : D.cycles) (hx : On height n x.val) :
    D.boundaries.mkQ x = 0 ↔ ∃ b : J → ℤ, On height (n+1) b ∧ D.d b=x.val := by
  constructor
  · intro hz
    obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
    have he : D.d b=x.val := congrArg Subtype.val hb
    refine ⟨cut height (n+1) b,cut_on _ _ _,?_⟩
    rw [← cut_d height D A entry drop n,he,cut_fix height n x.val hx]
  · rintro ⟨b,_,hb⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨b,Subtype.ext hb⟩

variable (height' : K → ℕ)
variable (E : Complex ℤ (K → ℤ)) (B : Matrix K K ℤ)
variable (entry' : ∀ (x : K → ℤ) a, E.d x a=∑ b : K,B a b*x b)
variable (drop' : ∀ a b, B a b≠0 → height' a+1=height' b)
variable (f : (J → ℤ) →ₗ[ℤ] (K → ℤ)) (hf : ∀ x, E.d (f x)=f (D.d x))
variable (C : Matrix K J ℤ)
variable (entryf : ∀ (x : J → ℤ) a, f x a=∑ b : J,C a b*x b)
variable (same : ∀ a b, C a b≠0 → height' a=height b)

include entryf same in
theorem cut_commutes (n : ℕ) (x : J → ℤ) : cut height' n (f x)=f (cut height n x) := by
  funext a
  change (if height' a=n then f x a else 0) = _
  rw [entryf,entryf,Finset.ite_sum_zero]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : C a b=0
  · simp [h]
  · have hc := same a b h
    change (if height' a=n then C a b*x b else 0) =
      C a b*(if height b=n then x b else 0)
    rw [hc]
    split <;> simp

include entry drop entry' drop' entryf same in
theorem grade_image_eq (n : ℕ)
    (hs : Function.Surjective (Complex.homologyMap f hf)) :
    (grade height D n).map (Complex.homologyMap f hf) = grade height' E n := by
  ext u
  constructor
  · rintro ⟨z,⟨b,hb,rfl⟩,rfl⟩
    refine ⟨Complex.cyclesMap f hf b,?_,rfl⟩
    change On height' n (f b.val)
    rw [← cut_fix height n b.val hb,← cut_commutes height height' f C entryf same]
    exact cut_on _ _ _
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨y,hy⟩ := hs (E.boundaries.mkQ x)
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective D.boundaries y
    have h : (Submodule.Quotient.mk (Complex.cyclesMap f hf z) : E.Homology) =
        Submodule.Quotient.mk x := hy
    obtain ⟨b,hb⟩ := (Submodule.Quotient.eq _).mp h
    have hb' : E.d b=f z.val-x.val := congrArg Subtype.val hb
    let t : D.cycles := ⟨cut height n z.val,cut_cycles height D A entry drop n z⟩
    refine ⟨D.boundaries.mkQ t,⟨t,cut_on _ _ _,rfl⟩,?_⟩
    change (Submodule.Quotient.mk (Complex.cyclesMap f hf t) : E.Homology) =
      Submodule.Quotient.mk x
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨cut height' (n+1) b,Subtype.ext ?_⟩
    change E.d (cut height' (n+1) b)= f (cut height n z.val)-x.val
    rw [← cut_d height' E B entry' drop' n,hb',map_sub,
      cut_commutes height height' f C entryf same,cut_fix height' n x.val hx]

include entry drop entry' drop' entryf same in
noncomputable def grade_equiv (n : ℕ)
    (hb : Function.Bijective (Complex.homologyMap f hf)) :
    grade height D n ≃ₗ[ℤ] grade height' E n :=
  ((LinearEquiv.ofBijective (Complex.homologyMap f hf) hb).submoduleMap (grade height D n)).trans
    (LinearEquiv.ofEq _ _ (grade_image_eq height D A entry drop height' E B entry' drop' f hf C entryf same n hb.2))

end Cut
end KneserIntegral.HeightHomology
#print axioms KneserIntegral.HeightHomology.grade_equiv
#print axioms KneserIntegral.HeightHomology.homogeneous_boundary
