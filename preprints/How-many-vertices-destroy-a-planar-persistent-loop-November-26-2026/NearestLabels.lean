import HubCuts

namespace PlanarVertex
variable {W L : Type*}

/-- A combinatorial walk of a specified edge count. -/
inductive Steps (G : W → W → Prop) : W → W → ℕ → Prop
  | nil (a : W) : Steps G a a 0
  | cons {a b c : W} {n : ℕ} : G a b → Steps G b c n → Steps G a c (n+1)

namespace Steps
variable {G : W → W → Prop}

theorem append {a b c : W} {n m : ℕ}
    (p : Steps G a b n) (q : Steps G b c m) : Steps G a c (n+m) := by
  induction p with
  | nil => simpa using q
  | cons e _ ih => simpa only [Nat.succ_add] using Steps.cons e (ih q)

theorem reverse (sym : Symmetric G) {a b : W} {n : ℕ}
    (p : Steps G a b n) : Steps G b a n := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact ih.append (.cons (sym e) (.nil _))

theorem finds_changed_edge (mark : W → L) {a b : W} {n : ℕ}
    (p : Steps G a b n) (dif : mark a ≠ mark b) :
    ∃ u v i j, Steps G a u i ∧ G u v ∧ mark u ≠ mark v ∧ Steps G v b j ∧ i+1+j=n := by
  classical
  induction p with
  | nil => exact False.elim (dif rfl)
  | @cons a x b n e p ih =>
    by_cases h : mark a=mark x
    · obtain ⟨u,v,i,j,pi,uv,nv,q,he⟩ := ih (fun hx=>dif (h.trans hx))
      refine ⟨u,v,i+1,j,.cons e pi,uv,nv,q,?_⟩
      omega
    · exact ⟨a,x,0,n,.nil _,e,h,p,by omega⟩
end Steps

/-- Multi-source BFS needs only one nearest terminal at every vertex.
An equal-distance tie may be broken arbitrarily. -/
theorem nearest_owner_budget (G : W → W → Prop) (sym : Symmetric G)
    (T : W → Prop) (color : W → L) (owner : W → W) (d : W → ℕ)
    (ht : ∀ w, T (owner w)) (self : ∀ w, T w → owner w=w)
    (cert : ∀ w, Steps G (owner w) w (d w))
    (best : ∀ t w n, T t → Steps G t w n → d w≤n)
    (k : ℕ) :
    (∃ a b n, T a ∧ T b ∧ color a≠color b ∧ Steps G a b n ∧ n≤k) ↔
    ∃ u v, G u v ∧ color (owner u)≠color (owner v) ∧ d u+1+d v≤k := by
  constructor
  · rintro ⟨a,b,n,ha,hb,hm,hp,hk⟩
    have h : color (owner a) ≠ color (owner b) := by rwa [self _ ha,self _ hb]
    obtain ⟨u,v,i,j,pa,e,he,pb,hn⟩ := hp.finds_changed_edge (color ∘ owner) h
    have h₁ := best a u i ha pa
    have h₂ := best b v j hb (pb.reverse sym)
    exact ⟨u,v,e,he,by omega⟩
  · rintro ⟨u,v,e,h,hk⟩
    have p := (cert u).append (.cons e ((cert v).reverse sym))
    exact ⟨owner u,owner v,d u+(d v+1),ht _,ht _,h,p,by omega⟩

def radialAdj (I : V → W → Prop) (S : Finset V) : W ⊕ V → W ⊕ V → Prop
  | .inl a,.inr v => v∈S ∧ I v a
  | .inr v,.inl a => v∈S ∧ I v a
  | _,_ => False

theorem trace_is_radial_walk (I : V → W → Prop) (S : Finset V) {a b : W} {xs : List V}
    (p : Trace I S a b xs) : Steps (radialAdj I S) (.inl a) (.inl b) (2*xs.length) := by
  induction p with
  | nil => exact .nil _
  | @cons a b c v xs hv h₁ h₂ _ ih =>
    have q : Steps (radialAdj I S) (.inl a) (.inl c) (2*xs.length+1+1) :=
      .cons (b:=Sum.inr v) ⟨hv,h₁⟩ (.cons (b:=Sum.inl b) ⟨hv,h₂⟩ ih)
    simpa [Nat.mul_succ,Nat.add_assoc] using q

theorem radial_walk_is_trace (I : V → W → Prop) (S : Finset V)
    {a b : W} {n : ℕ} (p : Steps (radialAdj I S) (.inl a) (.inl b) n) :
    ∃ xs, Trace I S a b xs ∧ n=2*xs.length := by
  have aux (a b : W ⊕ V) (n : ℕ) (p : Steps (radialAdj I S) a b n) :
      ∀ x y : W, a=Sum.inl x → b=Sum.inl y →
      ∃ xs, Trace I S x y xs ∧ n=2*xs.length := by
    intro x y ha hb
    induction n using Nat.strong_induction_on generalizing a b x y with
    | h n ih =>
      subst a; subst b
      cases p with
      | nil => exact ⟨[],.nil _,rfl⟩
      | @cons a u b m e q =>
        cases u with
        | inl z => exact False.elim e
        | inr v =>
          cases q with
          | @cons u z b j e₂ q₂ =>
            cases z with
            | inr w => exact False.elim e₂
            | inl w =>
              obtain ⟨xs,ht,he⟩ := ih j (by omega) _ _ q₂ w y rfl rfl
              refine ⟨v::xs,.cons e.1 e.2 e₂.2 ht,?_⟩
              simp only [List.length_cons,Nat.mul_succ]
              omega
  exact aux _ _ _ p a b rfl rfl

#print axioms nearest_owner_budget
#print axioms trace_is_radial_walk
#print axioms radial_walk_is_trace
end PlanarVertex
