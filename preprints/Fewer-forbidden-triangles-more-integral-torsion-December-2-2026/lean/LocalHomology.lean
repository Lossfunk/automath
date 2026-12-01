import LocalCheck

noncomputable section
namespace TriangleLocal

def supported (cells : List Nat) (v : Chain) : Prop :=
  ∀ a ∈ v, a.1 ∈ cells

theorem raw_supported (f : Nat → Chain) {s t : List Nat} (v : Chain)
    (h : supported s v) (hf : ∀ x ∈ s, supported t (f x)) :
    supported t (applyRaw f v) := by
  intro r hr
  rcases List.mem_flatMap.mp hr with ⟨⟨a,k⟩,ha,hb⟩
  change r ∈ (f a).map (fun (x,j) => (x,k*j)) at hb
  obtain ⟨u,hu,e⟩ := List.mem_map.mp hb
  have hfirst : u.1 = r.1 := by
    rcases u with ⟨i,j⟩
    have e' : (i,k*j) = r := e
    have hh := congrArg (fun u : Nat × Int => u.1) e'
    exact hh
  rw [← hfirst]
  exact hf a (h (a,k) ha) u hu

theorem all_cols (f : Nat → Chain) (s : List Nat)
    (h : ∀ m ∈ s, lin (f m) = 0) (v : Chain) (hv : supported s v) :
    linMap f (lin v) = 0 := by
  induction v with
  | nil => simp [lin]
  | cons a v ih =>
      obtain ⟨r,k⟩ := a
      simp only [lin,map_add,lmap_single,h r (hv (r,k) (by simp)),zsmul_zero,zero_add]
      exact ih (fun x hx => hv x (by simp [hx]))

theorem raw_projection_boundary (v : Chain) (hv : supported cells3 v) :
    linMap project (linMap bd (lin v)) = 0 := by
  induction v with
  | nil => simp [lin]
  | cons a v ih =>
      obtain ⟨r,k⟩ := a
      have h := agrees_vec (kills_boundaries r (hv (r,k) (by simp)))
      rw [lin_raw] at h
      simp only [lin,map_add,lmap_single,map_zsmul,h,lin,zsmul_zero,zero_add]
      exact ih (fun x hx => hv x (by simp [hx]))

theorem projection_cycles (v : Chain) (hv : supported [0,1,2,3] v) :
    linMap project (linMap generators (lin v)) = lin v := by
  induction v with
  | nil => simp [lin]
  | cons a v ih =>
      obtain ⟨r,k⟩ := a
      have h := agrees_vec (basis_projection r (hv (r,k) (by simp)))
      rw [lin_raw] at h
      simp only [lin,map_add,lmap_single,map_zsmul,h,add_zero,
        ih (fun x hx => hv x (by simp [hx]))]
      rw [Finsupp.smul_single]
      congr 1
      simp

theorem reconstruct_on_chain (v : Chain) (hv : supported cells2 v) :
    linMap bd (linMap surfaceFill (lin v)) +
    linMap treeFill (linMap bd (lin v)) +
    linMap generators (linMap project (lin v)) = lin v := by
  induction v with
  | nil => simp [lin]
  | cons a v ih =>
      obtain ⟨r,k⟩ := a
      have h := agrees_vec (contraction_cols r (hv (r,k) (by simp)))
      simp only [contraction,lin_append,lin_raw,lin,add_zero] at h
      simp only [lin,lmap_single,map_add,map_zsmul]
      have hh := congrArg (k • ·) h
      dsimp only at hh
      rw [zsmul_add,zsmul_add,Finsupp.smul_single] at hh
      have he : k • (1:ℤ) = k := by simp
      rw [he] at hh
      have hi := ih (fun x hx => hv x (by simp [hx]))
      calc
        _ = (k • linMap bd (lin (surfaceFill r)) +
            k • linMap treeFill (lin (bd r)) +
            k • linMap generators (lin (project r))) +
          (linMap bd (linMap surfaceFill (lin v)) +
            linMap treeFill (linMap bd (lin v)) +
            linMap generators (linMap project (lin v))) := by abel
        _ = _ := by rw [hh,hi]

theorem projections_onto_cycles (u : Chain) (hu : supported [0,1,2,3] u) :
    ∃ v : Chain, supported cells2 v ∧ linMap bd (lin v) = 0 ∧
      linMap project (lin v) = lin u := by
  refine ⟨applyRaw generators u, raw_supported _ _ hu (fun j hj x hx =>
    basis_support j hj x.1 x.2 (by simpa using hx)),?_,?_⟩
  · rw [lin_raw]
    induction u with
    | nil => simp [lin]
    | cons a u ih =>
      obtain ⟨r,k⟩ := a
      have h := agrees_vec (basis_cycles r (hu (r,k) (by simp)))
      rw [lin_raw] at h
      simp only [lin,map_add,lmap_single,map_zsmul,h,zsmul_zero,zero_add]
      exact ih (fun x hx => hu x (by simp [hx]))
  · rw [lin_raw]
    exact projection_cycles u hu

/-- The four-vertex triangle-free link's degree-two cycles modulo actual face boundaries
are exactly its four integral coordinates. -/
theorem actual_local_homology :
    (∀ v : Chain, supported (actualCells 2) v →
      linMap bd (lin v) = 0 →
      (linMap project (lin v) = 0 ↔
        ∃ f : Chain, supported (actualCells 3) f ∧ linMap bd (lin f) = lin v)) ∧
    (∀ u : Chain, supported [0,1,2,3] u →
      ∃ v : Chain, supported (actualCells 2) v ∧ linMap bd (lin v) = 0 ∧
        linMap project (lin v) = lin u) := by
  rw [exact_cells2,exact_cells3]
  refine ⟨?_,projections_onto_cycles⟩
  intro v hv hz
  constructor
  · intro hp
    have h := reconstruct_on_chain v hv
    rw [hz,hp,map_zero,map_zero,add_zero,add_zero] at h
    refine ⟨applyRaw surfaceFill v,raw_supported _ _ hv (fun a ha x hx =>
      fill_supported a ha x.1 x.2 (by simpa using hx)),?_⟩
    rwa [lin_raw]
  · rintro ⟨f,hf,h⟩
    rw [← h,raw_projection_boundary f hf]

end TriangleLocal
#print axioms TriangleLocal.actual_local_homology
