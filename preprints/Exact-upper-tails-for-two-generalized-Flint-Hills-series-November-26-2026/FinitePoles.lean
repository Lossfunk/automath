import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace FlintHills

/-- Count two sides for an interior pole, one for either endpoint. -/
noncomputable def poleSides (a : ℝ) : ℝ :=
  if a = 0 ∨ a = 1 then 1 else 2

/-- Volume of a small interval around an isolated pole, restricted to the unit interval. -/
theorem pole_ball_volume {a r δ : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hδ : δ ≤ 1) (hleft : a = 0 ∨ δ ≤ a) (hright : a = 1 ∨ δ ≤ 1 - a)
    (hr : 0 ≤ r) (hrδ : r ≤ δ) :
    volume (Icc (0:ℝ) 1 ∩ Ioo (a-r) (a+r)) =
      ENNReal.ofReal (poleSides a * r) := by
  rcases eq_or_lt_of_le hr with hr0 | hrpos
  · subst r
    simp
  by_cases h0 : a = 0
  · subst a
    have hr1 : r ≤ 1 := hrδ.trans hδ
    have hset : Icc (0:ℝ) 1 ∩ Ioo (0-r) (0+r) = Ico 0 r := by
      ext x
      simp only [mem_inter_iff, mem_Icc, mem_Ioo, mem_Ico]
      constructor
      · rintro ⟨⟨hx,_⟩,⟨_,hy⟩⟩
        exact ⟨hx, by linarith⟩
      · rintro ⟨hx,hy⟩
        exact ⟨⟨hx,hy.le.trans hr1⟩,⟨by linarith,by linarith⟩⟩
    rw [hset, Real.volume_Ico]
    simp [poleSides]
  by_cases h1 : a = 1
  · subst a
    have hr1 : r ≤ 1 := hrδ.trans hδ
    have hset : Icc (0:ℝ) 1 ∩ Ioo (1-r) (1+r) = Ioc (1-r) 1 := by
      ext x
      simp only [mem_inter_iff, mem_Icc, mem_Ioo, mem_Ioc]
      constructor
      · rintro ⟨⟨_,hx⟩,⟨hy,_⟩⟩
        exact ⟨hy,hx⟩
      · rintro ⟨hx,hy⟩
        exact ⟨⟨by linarith,hy⟩,⟨hx,by linarith⟩⟩
    rw [hset, Real.volume_Ioc]
    simp [poleSides]
  have hl : r ≤ a := hrδ.trans (hleft.resolve_left h0)
  have hh : r ≤ 1-a := hrδ.trans (hright.resolve_left h1)
  have hs : Icc (0:ℝ) 1 ∩ Ioo (a-r) (a+r) = Ioo (a-r) (a+r) := by
    apply inter_eq_right.mpr
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  rw [hs, Real.volume_Ioo]
  simp [poleSides,h0,h1]
  congr 1
  linarith

#print axioms pole_ball_volume

/-- An eventually shrinking interval having one or two sides inside the unit
interval contributes exactly its width after normalization. -/
theorem normalized_pole_ball_eventually {a δ c : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1) (hleft : a = 0 ∨ δ ≤ a)
    (hright : a = 1 ∨ δ ≤ 1 - a) (hc : 0 ≤ c) :
    ∀ᶠ u : ℝ in atTop,
      u * (volume (Icc (0:ℝ) 1 ∩ Ioo (a-c/u) (a+c/u))).toReal =
        poleSides a * c := by
  filter_upwards [eventually_gt_atTop (max (0:ℝ) (c/δ))] with u hu
  have hu0 : 0 < u := (le_max_left _ _).trans_lt hu
  have hud : c/δ < u := (le_max_right _ _).trans_lt hu
  have hrd : c/u ≤ δ := (div_le_iff₀ hu0).mpr (by
    have := (div_lt_iff₀ hδ0).mp hud
    linarith [mul_comm u δ])
  rw [pole_ball_volume ha hδ hleft hright (div_nonneg hc hu0.le) hrd,
    ENNReal.toReal_ofReal (mul_nonneg (by unfold poleSides; split <;> norm_num) (div_nonneg hc hu0.le))]
  field_simp

#print axioms normalized_pole_ball_eventually

theorem poleSides_nonneg (a : ℝ) : 0 ≤ poleSides a := by
  unfold poleSides
  split <;> norm_num

noncomputable def poleInterval (a r : ℝ) : Set ℝ :=
  Icc (0:ℝ) 1 ∩ Ioo (a-r) (a+r)

theorem poleInterval_mono (a : ℝ) : Monotone (poleInterval a) := by
  intro u v huv x hx
  exact ⟨hx.1,⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩

theorem normalized_pole_union_eventually (P : Finset ℝ) (δ c : ℝ → ℝ)
    (hP : ∀ a ∈ P, a ∈ Icc (0:ℝ) 1)
    (hδ0 : ∀ a ∈ P, 0 < δ a) (hδ : ∀ a ∈ P, δ a ≤ 1)
    (hleft : ∀ a ∈ P, a = 0 ∨ δ a ≤ a)
    (hright : ∀ a ∈ P, a = 1 ∨ δ a ≤ 1 - a)
    (hc : ∀ a ∈ P, 0 ≤ c a)
    (hdisj : PairwiseDisjoint (↑P : Set ℝ) (fun a => poleInterval a (δ a))) :
    ∀ᶠ u : ℝ in atTop,
      u * (volume (⋃ a ∈ P, poleInterval a (c a/u))).toReal =
        ∑ a ∈ P, poleSides a * c a := by
  have hb : ∀ᶠ u : ℝ in atTop, ∀ a ∈ P,
      u * (volume (poleInterval a (c a/u))).toReal = poleSides a * c a := by
    rw [Filter.eventually_all_finset]
    intro a ha
    exact normalized_pole_ball_eventually (hP a ha) (hδ0 a ha) (hδ a ha)
      (hleft a ha) (hright a ha) (hc a ha)
  have hR : ∀ᶠ u : ℝ in atTop, ∀ a ∈ P, c a/u ≤ δ a := by
    rw [Filter.eventually_all_finset]
    intro a ha
    filter_upwards [eventually_gt_atTop (max (0:ℝ) (c a/δ a))] with u hu
    exact (div_le_iff₀ ((le_max_left _ _).trans_lt hu)).mpr (by
      have := (div_lt_iff₀ (hδ0 a ha)).mp ((le_max_right _ _).trans_lt hu)
      linarith [mul_comm u (δ a)])
  filter_upwards [hb,hR] with u hb hR
  rw [measure_biUnion_finset]
  · rw [ENNReal.toReal_sum]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hb
    · intro a _
      exact ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        (measure_mono inter_subset_left)
  · intro a ha b hbp hab
    exact (hdisj ha hbp hab).mono (poleInterval_mono a (hR a ha)) (poleInterval_mono b (hR b hbp))
  · intro a _
    exact measurableSet_Icc.inter measurableSet_Ioo

#print axioms normalized_pole_union_eventually


noncomputable def finitePoleTail (P : Finset ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  u * (volume ((Icc (0:ℝ) 1 \ (P : Set ℝ)) ∩ {x | u < f x})).toReal

theorem finite_pole_squeeze (P : Finset ℝ) (f c : ℝ → ℝ)
    (hP : ∀ a ∈ P, a ∈ Icc (0:ℝ) 1)
    (hgeo : ∀ ε > 0, ∃ δ : ℝ → ℝ,
      (∀ a ∈ P, 0 < δ a ∧ δ a ≤ 1 ∧ (a = 0 ∨ δ a ≤ a) ∧ (a = 1 ∨ δ a ≤ 1-a)) ∧
      PairwiseDisjoint (↑P : Set ℝ) (fun a => poleInterval a (δ a)) ∧
      (∀ a ∈ P, ∀ x ∈ poleInterval a (δ a), x ∉ (P : Set ℝ) →
        abs (|x-a| * f x - c a) ≤ ε) ∧
      (∃ M : ℝ, ∀ x ∈ (Icc (0:ℝ) 1 \ (P : Set ℝ)), x ∉ ⋃ a ∈ P, poleInterval a (δ a) →
        f x ≤ M))
    (hc : ∀ a ∈ P, 0 ≤ c a) :
    Tendsto (finitePoleTail P f) atTop (𝓝 (∑ a ∈ P, poleSides a * c a)) := by
  classical
  have hvec : ∀ ε > 0, ∀ᶠ u : ℝ in atTop,
      (∑ a ∈ P, poleSides a * max (c a-ε) 0) ≤ finitePoleTail P f u ∧
        finitePoleTail P f u ≤ ∑ a ∈ P, poleSides a * (c a+ε) := by
    intro ε hε
    obtain ⟨δ, hδ, hd, hnear, M, hfar⟩ := hgeo ε hε
    let r₁ : ℝ → ℝ := fun a => max (c a-ε) 0
    let r₂ : ℝ → ℝ := fun a => c a+ε
    have huv (r : ℝ → ℝ) (hr : ∀ a ∈ P, 0 ≤ r a) :=
      normalized_pole_union_eventually P δ r hP (fun a ha => (hδ a ha).1)
        (fun a ha => (hδ a ha).2.1) (fun a ha => (hδ a ha).2.2.1)
        (fun a ha => (hδ a ha).2.2.2) hr hd
    have hr : ∀ᶠ u : ℝ in atTop, ∀ a ∈ P, r₁ a / u ≤ δ a := by
      rw [Filter.eventually_all_finset]
      intro a ha
      filter_upwards [eventually_gt_atTop (max (0:ℝ) (r₁ a/δ a))] with u hu
      apply (div_le_iff₀ ((le_max_left _ _).trans_lt hu)).mpr
      have hh := (div_lt_iff₀ (hδ a ha).1).mp ((le_max_right _ _).trans_lt hu)
      linarith [mul_comm u (δ a)]
    filter_upwards [huv r₁ (fun _ _ => le_max_right _ _),
      huv r₂ (fun a ha => add_nonneg (hc a ha) hε.le),
      hr, eventually_gt_atTop (max M 0)] with u hv₁ hv₂ hr hu
    have hu0 : 0 < u := (le_max_right _ _).trans_lt hu
    have hvol : volume (Icc (0:ℝ) 1) ≠ ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    let E : Set ℝ := ((Icc (0:ℝ) 1 \ (P : Set ℝ)) ∩ {x | u < f x})
    let L : Set ℝ := ⋃ a ∈ P, poleInterval a (r₁ a/u)
    let U : Set ℝ := ⋃ a ∈ P, poleInterval a (r₂ a/u)
    have hL : L \ (P : Set ℝ) ⊆ E := by
      intro x hx
      obtain ⟨a,ha,hxa⟩ := Set.mem_iUnion₂.mp hx.1
      have hxp := hx.2
      have hn := (abs_le.mp (hnear a ha x (poleInterval_mono a (hr a ha) hxa) hxp)).1
      have hxd : 0 < |x-a| := abs_pos.mpr (sub_ne_zero.mpr (by
        intro h; apply hxp; simpa [h] using ha))
      have hxlt : |x-a| < r₁ a / u := abs_lt.mpr ⟨by linarith [hxa.2.1], by linarith [hxa.2.2]⟩
      have hrpos : 0 < r₁ a := by
        have := (lt_div_iff₀ hu0).mp (hxd.trans hxlt)
        linarith [mul_pos hxd hu0]
      have heq : r₁ a = c a-ε := by
        dsimp [r₁] at *
        rcases le_total (c a-ε) 0 with hh | hh
        · simp [max_eq_right hh] at hrpos
        · exact max_eq_left hh
      have hh := (lt_div_iff₀ hu0).mp hxlt
      rw [heq] at hh
      refine ⟨⟨hxa.1,hxp⟩, (lt_of_mul_lt_mul_left ?_ hxd.le)⟩
      linarith
    have hU : E ⊆ U := by
      intro x hx
      have hxnear : x ∈ ⋃ a ∈ P, poleInterval a (δ a) := by
        by_contra hn
        exact (not_le_of_gt ((le_max_left _ _).trans_lt hu)) (hx.2.le.trans (hfar x hx.1 (by exact hn)))
      obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hxnear
      have hn := (abs_le.mp (hnear a ha x hxa hx.1.2)).2
      have hxd : 0 < |x-a| := abs_pos.mpr (sub_ne_zero.mpr (by
        intro h; apply hx.1.2; simpa [h] using ha))
      have hh : |x-a| * u < r₂ a := by
        dsimp [r₂]
        linarith [mul_lt_mul_of_pos_left hx.2 hxd]
      have hh' := abs_lt.mp ((lt_div_iff₀ hu0).mpr hh)
      exact Set.mem_iUnion₂.mpr ⟨a,ha,⟨hxa.1,⟨by linarith [hh'.1],by linarith [hh'.2]⟩⟩⟩
    have hpnull : volume (P : Set ℝ) = 0 := P.finite_toSet.countable.measure_zero _
    have heTop : volume E ≠ ⊤ := ne_top_of_le_ne_top hvol (measure_mono (fun _ hx => hx.1.1))
    have huTop : volume U ≠ ⊤ := by
      refine ne_top_of_le_ne_top hvol (measure_mono ?_)
      intro x hx
      obtain ⟨_,_,h⟩ := Set.mem_iUnion₂.mp hx
      exact h.1
    have hml := measure_mono (μ := volume) hL
    rw [measure_diff_null hpnull] at hml
    exact ⟨hv₁ ▸ mul_le_mul_of_nonneg_left (ENNReal.toReal_mono heTop hml) hu0.le,
      hv₂ ▸ mul_le_mul_of_nonneg_left (ENNReal.toReal_mono huTop (measure_mono hU)) hu0.le⟩
  have hlow : Continuous (fun ε : ℝ => ∑ a ∈ P, poleSides a * max (c a-ε) 0) := by fun_prop
  have hhigh : Continuous (fun ε : ℝ => ∑ a ∈ P, poleSides a * (c a+ε)) := by fun_prop
  have hL := hlow.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))
  have hU := hhigh.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))
  have hval : (∑ a ∈ P, poleSides a * max (c a - 0) 0) = ∑ a ∈ P, poleSides a * c a := by
    apply Finset.sum_congr rfl
    intro a ha; simp [max_eq_left (hc a ha)]
  rw [hval] at hL
  simp only [add_zero] at hU
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨ε, hεpos, hh⟩ := (hpos.and ((tendsto_order.mp hL).1 b hb)).exists
    filter_upwards [hvec ε hεpos] with u hu
    exact hh.trans_le hu.1
  · intro b hb
    obtain ⟨ε, hεpos, hh⟩ := (hpos.and ((tendsto_order.mp hU).2 b hb)).exists
    filter_upwards [hvec ε hεpos] with u hu
    exact hu.2.trans_lt hh

#print axioms finite_pole_squeeze


private theorem exists_pos_le_on_finset {ι : Type*} (P : Finset ι) (g : ι → ℝ)
    (hg : ∀ a ∈ P, 0 < g a) : ∃ r > 0, ∀ a ∈ P, r ≤ g a := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert a P ha ih =>
    obtain ⟨r,hr,hgr⟩ := ih (fun b hb => hg b (Finset.mem_insert_of_mem hb))
    refine ⟨min r (g a), lt_min hr (hg a (Finset.mem_insert_self a P)), ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hgr b hb)

theorem finite_poles_from_local (P : Finset ℝ) (f c : ℝ → ℝ)
    (hP : ∀ a ∈ P, a ∈ Icc (0:ℝ) 1)
    (hc : ∀ a ∈ P, 0 ≤ c a)
    (hlocal : ∀ a ∈ P, Tendsto (fun x : ℝ => |x-a| * f x) (𝓝[≠] a) (𝓝 (c a)))
    (hcont : ContinuousOn f ((Icc (0:ℝ) 1) \ (P : Set ℝ))) :
    Tendsto (finitePoleTail P f) atTop (𝓝 (∑ a ∈ P, poleSides a * c a)) := by
  classical
  apply finite_pole_squeeze P f c hP _ hc
  intro ε he
  have hneigh (a : ℝ) (ha : a ∈ P) : ∃ r > 0, ∀ x ∈ Metric.ball a r, x ≠ a →
      abs (|x-a| * f x - c a) ≤ ε := by
    have hh := (hlocal a ha) (Metric.ball_mem_nhds (c a) he)
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hh
    exact ⟨r,hr,fun x hx hxa => le_of_lt (by
      have hh' := hsub ⟨hx, hxa⟩
      exact (Real.dist_eq _ _) ▸ (Metric.mem_ball.mp hh'))⟩
  choose ρ hρ hloc using hneigh
  let g (a b : ℝ) := if a = b then 1 else |a-b| / 3
  have hg (a b : ℝ) : 0 < g a b := by
    by_cases hab : a = b
    · simp [g,hab]
    · simp [g,hab,div_pos (abs_pos.mpr (sub_ne_zero.mpr hab)) (by norm_num : (0:ℝ)<3)]
  have hsep (a : ℝ) : ∃ r > 0, ∀ b ∈ P, r ≤ g a b := exists_pos_le_on_finset P (g a) (fun b _ => hg a b)
  choose σ hσ hσ' using hsep
  let δ (a : ℝ) : ℝ := if ha : a ∈ P then
      min (ρ a ha) (min (σ a) (min 1 (min (if a=0 then 1 else a) (if a=1 then 1 else 1-a))))
    else 1
  have hgeom (a : ℝ) (ha : a ∈ P) :
      0 < δ a ∧ δ a ≤ 1 ∧ (a = 0 ∨ δ a ≤ a) ∧ (a = 1 ∨ δ a ≤ 1-a) ∧
      δ a ≤ ρ a ha ∧ δ a ≤ σ a := by
    have ha0 := (hP a ha).1
    have ha1 := (hP a ha).2
    simp only [δ, dif_pos ha, lt_min_iff, min_le_iff]
    have hlp : 0 < (if a=0 then 1 else a) := by
      split
      · exact zero_lt_one
      · exact lt_of_le_of_ne ha0 (Ne.symm ‹a ≠ 0›)
    have hrp : 0 < (if a=1 then 1 else 1-a) := by
      split
      · exact zero_lt_one
      · exact sub_pos.mpr (lt_of_le_of_ne ha1 ‹a ≠ 1›)
    refine ⟨⟨hρ a ha,hσ a,zero_lt_one,hlp,hrp⟩,by simp, ?_, ?_, by simp, by simp⟩
    · by_cases h0 : a=0 <;> simp [h0]
    · by_cases h1 : a=1 <;> simp [h1]
  have hd : PairwiseDisjoint (↑P : Set ℝ) (fun a => poleInterval a (δ a)) := by
    intro a ha b hb hab
    apply Set.disjoint_left.mpr
    intro x hxa hxb
    have hA : |x-a| < δ a := abs_lt.mpr ⟨by linarith [hxa.2.1],by linarith [hxa.2.2]⟩
    have hB : |x-b| < δ b := abs_lt.mpr ⟨by linarith [hxb.2.1],by linarith [hxb.2.2]⟩
    have hσA := (hgeom a ha).2.2.2.2.2.trans (hσ' a b hb)
    have hσB := (hgeom b hb).2.2.2.2.2.trans (hσ' b a ha)
    simp [g, hab] at hσA
    simp [g, Ne.symm hab, abs_sub_comm b a] at hσB
    have haux : |a-b| ≤ |x-a| + |x-b| := by
      have := abs_sub_le a x b
      rwa [abs_sub_comm a x] at this
    linarith [abs_nonneg (a-b)]
  have hbnd (a : ℝ) (ha : a ∈ P) (x : ℝ) (hx : x ∈ poleInterval a (δ a))
      (hn : x ∉ (P : Set ℝ)) : abs (|x-a| * f x - c a) ≤ ε := by
    apply hloc a ha x
    · rw [Metric.mem_ball, Real.dist_eq]
      exact (abs_lt.mpr ⟨by linarith [hx.2.1],by linarith [hx.2.2]⟩).trans_le
        (hgeom a ha).2.2.2.2.1
    · intro h; apply hn; simpa [h] using ha
  let V : Set ℝ := ⋃ a ∈ P, Ioo (a-δ a) (a+δ a)
  have hV : IsOpen V := isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => isOpen_Ioo))
  let K := Icc (0:ℝ) 1 \ V
  have hK : IsCompact K := isCompact_Icc.diff hV
  have hKP : K ⊆ Icc (0:ℝ) 1 \ (P : Set ℝ) := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    intro hxp
    apply hx.2
    have hp := (hgeom x hxp).1
    exact Set.mem_iUnion₂.mpr ⟨x,hxp,⟨by linarith,by linarith⟩⟩
  obtain ⟨M,hM⟩ := (hK.image_of_continuousOn (hcont.mono hKP)).bddAbove
  refine ⟨δ,fun a ha => ⟨(hgeom a ha).1,(hgeom a ha).2.1,
    (hgeom a ha).2.2.1,(hgeom a ha).2.2.2.1⟩,hd,hbnd,M,?_⟩
  intro x hx hfar
  apply hM
  refine ⟨x,⟨hx.1,?_⟩,rfl⟩
  intro h
  obtain ⟨a,ha,hxa⟩ := Set.mem_iUnion₂.mp h
  exact hfar (Set.mem_iUnion₂.mpr ⟨a,ha,⟨hx.1,hxa⟩⟩)

#print axioms finite_poles_from_local
end FlintHills
