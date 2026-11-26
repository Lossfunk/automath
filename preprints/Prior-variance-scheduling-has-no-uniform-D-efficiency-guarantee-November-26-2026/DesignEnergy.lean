import ARisk
namespace BradleyTerryA
open BradleyTerryVarianceSchedule (weight weight_pos)
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def fullAllocation (s : ℝ) : Option V → Option V → ℝ
  | none, none => 0
  | none, some _ => incidentMass V s
  | some _, none => incidentMass V s
  | some i, some j => if i=j then 0 else stableMass V s

noncomputable def leafAllocation (h : V) : Option V → ℝ
  | none => 1/2
  | some i => if i=h then 0 else 1/(2*(size V-1))

noncomputable def hubAllocation (h : V) (i j : Option V) : ℝ :=
  if i=some h then leafAllocation h j
  else if j=some h then leafAllocation h i
  else 0

omit [Fintype V] [DecidableEq V] in
lemma weight_symm (x y : ℝ) : weight (x-y) = weight (y-x) := by
  unfold weight
  rw [abs_sub_comm x y]

noncomputable def conductance (a : Option V → Option V → ℝ) (s : ℝ) (p : Sample V)
    (i j : Option V) : ℝ := a i j * weight (score s p i - score s p j)

noncomputable def graphEnergy {α : Type*} [Fintype α] (c : α → α → ℝ) (z : α → ℝ) : ℝ :=
  (∑ i, ∑ j, c i j * (z i-z j)^2)/2

lemma fullAllocation_symm (s : ℝ) (i j : Option V) :
    fullAllocation s i j = fullAllocation s j i := by
  cases i <;> cases j <;> simp [fullAllocation, eq_comm]

lemma hubAllocation_symm (h : V) (i j : Option V) :
    hubAllocation h i j = hubAllocation h j i := by
  by_cases hi : i=some h <;> by_cases hj : j=some h
  · rw [hi,hj]
  all_goals simp [hubAllocation,hi,hj]

lemma fullAllocation_nonneg (s : ℝ) (hn : 1 < size V) (i j : Option V) :
    0 ≤ fullAllocation s i j := by
  cases i <;> cases j <;> simp only [fullAllocation]
  all_goals first | exact le_rfl | exact (incident_pos hn s).le | split <;> first | exact le_rfl | exact (stable_pos hn s).le

lemma leafAllocation_nonneg (h : V) (hn : 1 < size V) (i : Option V) :
    0 ≤ leafAllocation h i := by
  cases i with
  | none => norm_num [leafAllocation]
  | some i =>
    simp only [leafAllocation]
    split
    · exact le_rfl
    · exact (div_pos zero_lt_one (mul_pos (by norm_num) (sub_pos.mpr hn))).le

lemma hubAllocation_nonneg (h : V) (hn : 1 < size V) (i j : Option V) :
    0 ≤ hubAllocation h i j := by
  unfold hubAllocation
  split
  · exact leafAllocation_nonneg h hn _
  · split
    · exact leafAllocation_nonneg h hn _
    · exact le_rfl

lemma fullModel_eq_graph (s : ℝ) (p : Sample V) (z : Option V → ℝ) :
    fullModel s p z = graphEnergy (conductance (fullAllocation s) s p) z := by
  unfold fullModel fullEnergy graphEnergy conductance
  simp only [Fintype.sum_option, Finset.sum_add_distrib, fullAllocation, zero_mul, zero_add, score,
    Option.elim_none, Option.elim_some, pq]
  have H (i j : V) : (if i=j then 0 else stableMass V s)*weight (p (some i)-p (some j)) *
      (z (some i)-z (some j))^2 = stableMass V s * weight (p (some i)-p (some j)) *
      (z (some i)-z (some j))^2 := by
    by_cases hh : i=j
    · subst j; simp
    · simp [hh]
  have R (i : V) : incidentMass V s*weight (s*p none-p (some i))*(z none-z (some i))^2
      = incidentMass V s*weight (p (some i)-s*p none)*(z (some i)-z none)^2 := by
    rw [weight_symm]
    ring
  simp_rw [H,R]
  ring

lemma hubC_eq_leaf (h : V) (s : ℝ) (p : Sample V) (i : Option V) :
    hubC h s p i = leafAllocation h i * weight (score s p i - score s p (some h)) := by
  cases i with
  | none => simp only [hubC,leafAllocation,score,Option.elim_some,Option.elim_none]; rw [weight_symm]
  | some i =>
    by_cases H : i=h <;> simp [hubC,leafAllocation,score,H]

lemma star_as_graph_aux {α : Type*} [Fintype α] [DecidableEq α] (o : α)
    (d : α → ℝ) (z : α → ℝ) :
    graphEnergy (fun i j => if i=o then d j else if j=o then d i else 0) z =
      starEnergy o d z := by
  unfold graphEnergy starEnergy
  have H (i j : α) :
      (if i=o then d j else if j=o then d i else 0)*(z i-z j)^2 =
      (if i=o then d j*(z j-z o)^2 else 0) +
      (if j=o then d i*(z i-z o)^2 else 0) := by
    by_cases hi : i=o <;> by_cases hj : j=o
    · subst i; subst j; simp
    · subst i; simp only [if_true,if_neg hj,add_zero]; ring
    · subst j; simp [hi]
    · simp [hi,hj]
  simp_rw [H,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:= fun i j => if i=o then d j*(z j-z o)^2 else 0)]
  simp

lemma hubModel_eq_graph (h : V) (s : ℝ) (p : Sample V) (z : Option V → ℝ) :
    hubModel h s p z = graphEnergy (conductance (hubAllocation h) s p) z := by
  unfold hubModel
  rw [← star_as_graph_aux]
  congr 1
  funext i j
  unfold conductance hubAllocation
  by_cases hi : i=some h
  · subst i
    simp only [if_true,hubC_eq_leaf]
    rw [weight_symm]
  · by_cases hj : j=some h
    · subst j
      simp [hi, hubC_eq_leaf]
    · simp [hi,hj]


lemma fullAllocation_total (hn : 1 < size V) (s : ℝ) :
    graphEnergy (fullAllocation (V:=V) s) (fun _ => 0) = 0 ∧
    (∑ i : Option V, ∑ j : Option V, fullAllocation s i j)/2 = 1 := by
  constructor
  · simp [graphEnergy]
  have H (i : V) : (∑ j : V, if i=j then 0 else stableMass V s) =
      (size V-1)*stableMass V s := by
    have E (j : V) : (if i=j then 0 else stableMass V s) =
        stableMass V s - (if i=j then stableMass V s else 0) := by
      by_cases hh : i=j <;> simp [hh]
    simp only [E, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_mul, one_mul, size]
  simp only [Fintype.sum_option, fullAllocation, zero_add, H, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  change (size V*incidentMass V s + size V*(incidentMass V s+(size V-1)*stableMass V s))/2 = 1
  have hn0 := size_pos hn
  have hd : 0 < s^2+size V := by positivity
  unfold incidentMass limitMass stableMass
  field_simp [hn0.ne',hd.ne']
  ring

lemma hubAllocation_total (h : V) (hn : 1 < size V) :
    (∑ i : Option V, ∑ j : Option V, hubAllocation h i j)/2 = 1 := by
  let o := (some h : Option V)
  let d := leafAllocation h
  have hd : d o = 0 := by simp [d,o,leafAllocation]
  have E (i j : Option V) : hubAllocation h i j =
      (if i=o then d j else 0) + (if j=o then d i else 0) := by
    by_cases hi : i=o <;> by_cases hj : j=o
    · subst i; subst j; simp [hubAllocation,o,d,leafAllocation]
    · simp [hubAllocation,hi,hj,o,d]
    · simp [hubAllocation,hi,hj,o,d]
    · simp [hubAllocation,hi,hj,o,d]
  simp_rw [E, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:= fun i j => if i=o then d j else 0)]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have H : (∑ i : Option V, d i) = 1 := by
    rw [Fintype.sum_option]
    let c := 1/(2*(size V-1))
    have HH (i : V) : d (some i) = c-(if i=h then c else 0) := by
      by_cases he : i=h <;> simp [d,leafAllocation,c,he]
    simp only [HH, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change 1/2+(size V*c-c)=1
    have hN : 0 < size V-1 := sub_pos.mpr hn
    dsimp [c]
    field_simp [hN.ne']
    ring
  rw [H]
  norm_num

noncomputable def laplacian {α : Type*} [Fintype α] [DecidableEq α] (c : α → α → ℝ) :
    Matrix α α ℝ := fun i j => (if i=j then ∑ k, c i k else 0)-c i j

lemma laplacian_row_zero {α : Type*} [Fintype α] [DecidableEq α] (c : α → α → ℝ) (i : α) :
    ∑ j, laplacian c i j = 0 := by
  simp [laplacian,Finset.sum_sub_distrib]

lemma laplacian_symm {α : Type*} [Fintype α] [DecidableEq α] (c : α → α → ℝ)
    (hs : ∀ i j, c i j = c j i) (i j : α) : laplacian c i j = laplacian c j i := by
  by_cases h : i=j
  · subst j; rfl
  · have hji : j ≠ i := Ne.symm h
    simp [laplacian,h,hji,hs i j]

lemma laplacian_mulVec {α : Type*} [Fintype α] [DecidableEq α] (c : α → α → ℝ)
    (z : α → ℝ) (i : α) :
    (Matrix.mulVec (laplacian c) z) i = ∑ j, c i j*(z i-z j) := by
  unfold Matrix.mulVec dotProduct
  simp only [laplacian,sub_mul,Finset.sum_sub_distrib,mul_sub,← Finset.sum_mul]
  have H (j : α) : (if i=j then ∑ k, c i k else 0)*z j =
      (if i=j then (∑ k, c i k)*z i else 0) := by
    by_cases h : i=j <;> simp [h]
  simp [H]

lemma laplacian_energy {α : Type*} [Fintype α] [DecidableEq α] (c : α → α → ℝ)
    (hs : ∀ i j, c i j = c j i) (z : α → ℝ) :
    dotProduct z (Matrix.mulVec (laplacian c) z) = graphEnergy c z := by
  unfold dotProduct graphEnergy
  simp only [laplacian_mulVec, Finset.mul_sum]
  have H : (∑ i, ∑ j, z i*(c i j*(z i-z j))) =
      ∑ i, ∑ j, z j*(c i j*(z j-z i)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [hs j i]))
  have E : ∀ i j, c i j*(z i-z j)^2 =
      z i*(c i j*(z i-z j)) + z j*(c i j*(z j-z i)) := by intro i j; ring
  simp_rw [E, Finset.sum_add_distrib]
  linarith

lemma graphEnergy_pos_of_dominates {α : Type*} [Fintype α] [DecidableEq α]
    {c : α → α → ℝ} {o : α} {d : α → ℝ}
    (hd0 : ∀ i, 0 ≤ d i) (hd : ∀ i ≠ o, 0 < d i)
    (hE : ∀ z, starEnergy o d z ≤ graphEnergy c z) (z : α → ℝ)
    (hz : ∃ i j, z i ≠ z j) : 0 < graphEnergy c z := by
  obtain ⟨i,j,hij⟩ := hz
  have H : 0 < (z i-z j)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hij)
  have L := star_path_energy hd0 hd i j z
  have hNN : 0 ≤ starEnergy o d z := Finset.sum_nonneg (fun k _ => mul_nonneg (hd0 k) (sq_nonneg _))
  have HP : 0 < starEnergy o d z := by
    by_contra! hh
    have hz := le_antisymm hh hNN
    rw [hz, mul_zero] at L
    exact (not_lt_of_ge L) H
  exact HP.trans_le (hE z)

#print axioms fullAllocation_total
#print axioms hubAllocation_total
#print axioms laplacian_energy
#print axioms graphEnergy_pos_of_dominates


omit [Fintype V] [DecidableEq V] in
lemma conductance_symm (a : Option V → Option V → ℝ) (ha : ∀ i j, a i j = a j i)
    (s : ℝ) (p : Sample V) (i j : Option V) :
    conductance a s p i j = conductance a s p j i := by
  unfold conductance
  rw [ha i j,weight_symm]

lemma full_laplacian_model (s : ℝ) (p : Sample V) (z : Option V → ℝ) :
    dotProduct z (Matrix.mulVec (laplacian (conductance (fullAllocation s) s p)) z) = fullModel s p z := by
  rw [laplacian_energy _ (conductance_symm _ (fullAllocation_symm s) s p), ← fullModel_eq_graph]

lemma hub_laplacian_model (h : V) (s : ℝ) (p : Sample V) (z : Option V → ℝ) :
    dotProduct z (Matrix.mulVec (laplacian (conductance (hubAllocation h) s p)) z) = hubModel h s p z := by
  rw [laplacian_energy _ (conductance_symm _ (hubAllocation_symm h) s p), ← hubModel_eq_graph]

lemma full_graphEnergy_pos (hn : 1 < size V) (s : ℝ) (p : Sample V)
    (z : Option V → ℝ) (hz : ∃ i j, z i ≠ z j) : 0 < fullModel s p z := by
  rw [fullModel_eq_graph]
  exact graphEnergy_pos_of_dominates (fullStar_nonneg hn s p) (fullStar_pos hn s p)
    (fun z => (fullModel_dominates hn s p z).trans_eq (fullModel_eq_graph s p z)) z hz

lemma hub_graphEnergy_pos (h : V) (hn : 1 < size V) (s : ℝ) (p : Sample V)
    (z : Option V → ℝ) (hz : ∃ i j, z i ≠ z j) : 0 < hubModel h s p z := by
  rw [hubModel_eq_graph]
  exact graphEnergy_pos_of_dominates (hubC_nonneg h hn s p) (hubC_pos h hn s p)
    (fun z => (hubModel_eq_graph h s p z).le) z hz

#print axioms full_laplacian_model
#print axioms hub_laplacian_model
#print axioms full_graphEnergy_pos
#print axioms hub_graphEnergy_pos

end BradleyTerryA
