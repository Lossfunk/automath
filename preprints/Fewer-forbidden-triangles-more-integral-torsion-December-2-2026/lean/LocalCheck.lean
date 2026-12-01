import LocalLinear

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
namespace TriangleLocal

theorem all_check {α : Type*} {p : α → Prop} [DecidablePred p] {xs : List α}
    (h : xs.all (fun x => decide (p x)) = true) : ∀ x ∈ xs, p x := by
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

theorem exact_cells1 : actualCells 1 = cells1 := by decide +kernel
theorem exact_cells2 : actualCells 2 = cells2 := by decide +kernel
theorem exact_cells3 : actualCells 3 = cells3 := by decide +kernel
theorem exact_cells4 : actualCells 4 = cells4 := by decide +kernel
theorem exact_triangles : actualTriangles = [81,138,545,770,1036,1296,2116,2208] := by decide +kernel

def contraction (m : ℕ) : Chain :=
  applyRaw bd (surfaceFill m) ++ applyRaw treeFill (bd m) ++
    applyRaw generators (project m)

theorem contraction_cols : ∀ m ∈ cells2, agrees (contraction m) [(m,1)] :=
  all_check (by decide +kernel)

theorem kills_boundaries : ∀ m ∈ cells3, agrees (applyRaw project (bd m)) [] :=
  all_check (by decide +kernel)

theorem local_bd_squared : ∀ m ∈ cells3, agrees (applyRaw bd (bd m)) [] :=
  all_check (by decide +kernel)

theorem full_triangle_cycles : ∀ m ∈ forbidden, agrees (applyRaw bd (bd m)) [] :=
  all_check (by decide +kernel)

theorem basis_projection : ∀ j ∈ [0,1,2,3], agrees (applyRaw project (generators j)) [(j,1)] :=
  all_check (by decide +kernel)

theorem basis_cycles : ∀ j ∈ [0,1,2,3], agrees (applyRaw bd (generators j)) [] :=
  all_check (by decide +kernel)

theorem basis_in_spanTriangles : ∀ j ∈ [0,1,2,3],
    agrees (generators j) (bd (spanTriangles[j]!)) :=
  all_check (by decide +kernel)

theorem boundary_support (m : ℕ) (hm : m ∈ cells3) (r : ℕ) (k : ℤ)
    (hr : (r,k) ∈ bd m) : r ∈ cells2 := by
  have h : ∀ m ∈ cells3,
      (bd m).all (fun r => decide (r.1 ∈ cells2)) = true :=
    all_check (by decide +kernel)
  have ha := all_check (h m hm) (r,k) hr
  exact ha

theorem basis_support (j : ℕ) (hj : j ∈ [0,1,2,3]) (r : ℕ) (k : ℤ)
    (hr : (r,k) ∈ generators j) : r ∈ cells2 := by
  have h : ∀ j ∈ [0,1,2,3],
      (generators j).all (fun r => decide (r.1 ∈ cells2)) = true :=
    all_check (by decide +kernel)
  exact all_check (h j hj) (r,k) hr

theorem project_support (m : ℕ) (hm : m ∈ cells2) (r : ℕ) (k : ℤ)
    (hr : (r,k) ∈ project m) : r ∈ [0,1,2,3] := by
  have h : ∀ m ∈ cells2, (project m).all (fun r => decide (r.1 ∈ [0,1,2,3])) = true :=
    all_check (by decide +kernel)
  exact all_check (h m hm) (r,k) hr

theorem fill_supported (m : ℕ) (hm : m ∈ cells2) (r : ℕ) (k : ℤ)
    (hr : (r,k) ∈ surfaceFill m) : r ∈ cells3 := by
  have h : ∀ m ∈ cells2, (surfaceFill m).all (fun r => decide (r.1 ∈ cells3)) = true :=
    all_check (by decide +kernel)
  exact all_check (h m hm) (r,k) hr

def triangleCoords (i : Nat) (orientation : Bool) : Chain :=
  applyRaw project (bd (forbidden[2*i+(if orientation then 1 else 0)]!))

theorem triangle_coords_sum :
    ∀ i ∈ [0,1,2,3], agrees (triangleCoords i false ++ triangleCoords i true)
      (scale (if i%2=0 then 1 else -1) banner) :=
  all_check (by decide +kernel)

theorem triangle_coords_forward :
    agrees (([0,1,2,3] : List Nat).flatMap (fun i => triangleCoords i false)) [] := by
  decide +kernel

end TriangleLocal
#print axioms TriangleLocal.exact_triangles
#print axioms TriangleLocal.contraction_cols
#print axioms TriangleLocal.triangle_coords_sum
