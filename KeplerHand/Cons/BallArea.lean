module

public import KeplerHand.Contracts.ConsArea

/-! The boundary area of a finite union of equal balls is the right derivative of its volume in the
radius (`hasDerivWithinAt_volume`). A point of the grown union outside the old one is assigned to a
nearest center `v`; its direction from `v` is then exposed. -/

@[expose] public section

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace KeplerHand
namespace Cons

/-! ### Cones and shells over a part of the sphere -/

/-- the points `s u` with `a < s ≤ b` and `u` a unit vector in `O` -/
def shell (O : Set V3) (a b : ℝ) : Set V3 := {x | a < ‖x‖ ∧ ‖x‖ ≤ b ∧ ‖x‖⁻¹ • x ∈ O}

theorem measurableSet_shell {O : Set V3} (hO : IsOpen O) (a b : ℝ) : MeasurableSet (shell O a b) := by
  have h : Measurable fun x : V3 => ‖x‖⁻¹ • x := by fun_prop
  exact (measurableSet_lt measurable_const measurable_norm).inter
    ((measurableSet_le measurable_norm measurable_const).inter (h hO.measurableSet))

theorem shell_subset (O : Set V3) (a b : ℝ) : shell O a b ⊆ closedBall 0 b := fun x hx => by
  simpa using hx.2.1

theorem shell_ne_top (O : Set V3) (a b : ℝ) : volume (shell O a b) ≠ ⊤ :=
  ((measure_mono (shell_subset O a b)).trans_lt measure_closedBall_lt_top).ne

theorem shell_scale (O : Set V3) {b : ℝ} (hb : 0 < b) : shell O 0 b = b • shell O 0 1 := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hb.ne']
  have hn : ‖b⁻¹ • x‖ = b⁻¹ * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hd : ‖b⁻¹ • x‖⁻¹ • b⁻¹ • x = ‖x‖⁻¹ • x := by
    rw [hn, smul_smul, mul_inv, inv_inv, mul_right_comm, mul_inv_cancel₀ hb.ne', one_mul]
  change _ ↔ 0 < ‖b⁻¹ • x‖ ∧ ‖b⁻¹ • x‖ ≤ 1 ∧ ‖b⁻¹ • x‖⁻¹ • b⁻¹ • x ∈ O
  rw [hd, hn]
  change 0 < ‖x‖ ∧ ‖x‖ ≤ b ∧ ‖x‖⁻¹ • x ∈ O ↔ _
  rw [inv_mul_le_iff₀ hb, mul_one]
  have : 0 < b⁻¹ * ‖x‖ ↔ 0 < ‖x‖ := mul_pos_iff_of_pos_left (by positivity)
  rw [this]

/-- the cone over a part of the sphere has a third of its area as volume -/
theorem cone_volume {O : Set V3} (hO : IsOpen O) :
    volume.real (shell O 0 1) = sphereArea.real ((↑) ⁻¹' O : Set (sphere (0 : V3) 1)) / 3 := by
  have hm : MeasurableSet ((↑) ⁻¹' O : Set (sphere (0 : V3) 1)) :=
    measurable_subtypeVal hO.measurableSet
  have e : (Ioo (0 : ℝ) 1 • ((↑) '' ((↑) ⁻¹' O : Set (sphere (0 : V3) 1))) : Set V3)
      = shell O 0 1 \ sphere 0 1 := by
    ext x
    simp only [Set.mem_smul, mem_image, mem_preimage, shell, Set.mem_sdiff, mem_ofPred_eq, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨s, hs, _, ⟨u, hu, rfl⟩, rfl⟩
      have hn : ‖s • (u : V3)‖ = s := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hs.1.le]
      rw [hn, smul_smul, inv_mul_cancel₀ hs.1.ne', one_smul]
      exact ⟨⟨hs.1, hs.2.le, hu⟩, hs.2.ne⟩
    · rintro ⟨⟨h0, h1, h2⟩, h3⟩
      refine ⟨‖x‖, ⟨h0, lt_of_le_of_ne h1 h3⟩, ‖x‖⁻¹ • x, ⟨⟨‖x‖⁻¹ • x, ?_⟩, h2, rfl⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
      · exact (by rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul] : ‖x‖ • ‖x‖⁻¹ • x = x)
  have := (volume : Measure V3).toSphere_apply' hm
  rw [e, measure_sdiff_null (Measure.addHaar_sphere _ _ _)] at this
  rw [measureReal_def, measureReal_def, sphereArea, this]
  simp

theorem shell_volume {O : Set V3} (hO : IsOpen O) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    volume.real (shell O a b)
      = (b ^ 3 - a ^ 3) / 3 * sphereArea.real ((↑) ⁻¹' O : Set (sphere (0 : V3) 1)) := by
  have key : ∀ {b : ℝ}, 0 < b → volume.real (shell O 0 b)
      = b ^ 3 / 3 * sphereArea.real ((↑) ⁻¹' O : Set (sphere (0 : V3) 1)) := by
    intro b hb
    rw [shell_scale O hb, measureReal_def, Measure.addHaar_smul, ENNReal.toReal_mul,
      ← measureReal_def, cone_volume hO, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_nonneg (by positivity)]
    simp; ring
  have e : shell O a b = shell O 0 b \ shell O 0 a := by
    ext x
    simp only [shell, Set.mem_sdiff, mem_ofPred_eq, not_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨ha.trans h1, h2, h3⟩, fun _ h => absurd h (not_le.2 h1)⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨not_le.1 fun h => h4 h1 h h3, h2, h3⟩
  have sub : shell O 0 a ⊆ shell O 0 b := fun x hx => ⟨hx.1, hx.2.1.trans hab, hx.2.2⟩
  rw [e, measureReal_sdiff sub (measurableSet_shell hO _ _) (shell_ne_top _ _ _),
    key (ha.trans_le hab), key ha]
  ring

/-! ### Nearest centers -/

/-- `v + r u` is farther than `r` from every other center, as a condition on `u` -/
def expo (S : Finset V3) (r : ℝ) (v : V3) : Set V3 :=
  {x | ∀ w ∈ S, w ≠ v → ⟪x, w - v⟫ < ‖w - v‖ ^ 2 / (2 * r)}

theorem isOpen_expo (S : Finset V3) (r : ℝ) (v : V3) : IsOpen (expo S r v) := by
  have : expo S r v = ⋂ w ∈ S, {x | w ≠ v → ⟪x, w - v⟫ < ‖w - v‖ ^ 2 / (2 * r)} := by
    ext; simp [expo]
  rw [this]
  refine isOpen_biInter_finset fun w _ => ?_
  by_cases h : w = v
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, forall_const]
    exact isOpen_lt (by fun_prop) continuous_const

theorem dist_sq (v w u : V3) (r : ℝ) (hu : ‖u‖ = 1) :
    dist (v + r • u) w ^ 2 = r ^ 2 - 2 * r * ⟪u, w - v⟫ + ‖w - v‖ ^ 2 := by
  rw [dist_eq_norm, show v + r • u - w = r • u - (w - v) by abel, norm_sub_sq_real, norm_smul, hu,
    inner_smul_left]
  simp; ring

theorem lt_dist_iff {v w u : V3} {r : ℝ} (hr : 0 < r) (hu : ‖u‖ = 1) :
    r < dist (v + r • u) w ↔ ⟪u, w - v⟫ < ‖w - v‖ ^ 2 / (2 * r) := by
  rw [lt_div_iff₀ (by positivity), ← sq_lt_sq₀ hr.le dist_nonneg, dist_sq v w u r hu]
  constructor <;> intro h <;> linarith

theorem exposed_eq (S : Finset V3) {r : ℝ} (hr : 0 < r) (v : V3) :
    exposed S r v = (↑) ⁻¹' expo S r v := by
  ext u
  simp only [exposed, expo, mem_ofPred_eq, mem_preimage, lt_dist_iff hr (norm_eq_of_mem_sphere u)]

theorem expo_anti (S : Finset V3) (v : V3) {r t : ℝ} (hr : 0 < r) (h : r ≤ t) :
    expo S t v ⊆ expo S r v := fun x hx w hw hwv =>
  (hx w hw hwv).trans_le (by gcongr)

theorem exposed_anti (S : Finset V3) (v : V3) {r t : ℝ} (hr : 0 < r) (h : r ≤ t) :
    exposed S t v ⊆ exposed S r v := by
  rw [exposed_eq S hr, exposed_eq S (hr.trans_le h)]
  exact preimage_mono (expo_anti S v hr h)

/-- a unit vector exposed at `r` is exposed at some larger radius -/
theorem iUnion_exposed (S : Finset V3) (v : V3) {r : ℝ} (hr : 0 < r) :
    ⋃ t : Ioi r, exposed S (t : ℝ) v = exposed S r v := by
  apply Subset.antisymm (iUnion_subset fun t => exposed_anti S v hr (le_of_lt t.2))
  intro u hu
  have hc : ∀ w ∈ S, ∀ᶠ t in 𝓝[>] r, w ≠ v → t < dist (v + t • (u : V3)) w := by
    intro w hw
    by_cases h : w = v
    · simp [h]
    · have c : ContinuousAt (fun t : ℝ => dist (v + t • (u : V3)) w - t) r := by fun_prop
      have := c.eventually (lt_mem_nhds (sub_pos.2 (hu w hw h)))
      filter_upwards [this.filter_mono nhdsWithin_le_nhds] with t ht _
      linarith
  obtain ⟨t, h1, h2⟩ := (((Finset.eventually_all S).2 hc).and self_mem_nhdsWithin).exists
  exact mem_iUnion.2 ⟨⟨t, h2⟩, h1⟩

instance : IsFiniteMeasure sphereArea := by unfold sphereArea; infer_instance

theorem tendsto_exposed (S : Finset V3) (v : V3) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t => sphereArea.real (exposed S t v)) (𝓝[>] r) (𝓝 (sphereArea.real (exposed S r v))) := by
  have a : Antitone fun t : Ioi r => exposed S (t : ℝ) v := fun s t h =>
    exposed_anti S v (hr.trans s.2) h
  have := tendsto_measure_iUnion_atBot (μ := sphereArea) a
  rw [iUnion_exposed S v hr] at this
  have := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp this
  exact (tendsto_comp_coe_Ioi_atBot (Order.IsPredPrelimit.of_dense r)).1 this

/-! ### The volume between two radii -/

theorem measurableSet_ballUnion (S : Finset V3) (r : ℝ) : MeasurableSet (ballUnion S r) :=
  S.measurableSet_biUnion fun _ _ => measurableSet_closedBall

theorem ballUnion_ne_top (S : Finset V3) (r : ℝ) : volume (ballUnion S r) ≠ ⊤ :=
  ((measure_biUnion_finset_le _ _).trans_lt
    (ENNReal.sum_lt_top.2 fun _ _ => measure_closedBall_lt_top)).ne

theorem ballUnion_mono (S : Finset V3) {r t : ℝ} (h : r ≤ t) : ballUnion S r ⊆ ballUnion S t :=
  biUnion_mono (fun _ h => h) fun _ _ => closedBall_subset_closedBall h

/-- the unit vector from `v` to `x` -/
theorem polar {v x : V3} (h : 0 < ‖x - v‖) :
    ‖‖x - v‖⁻¹ • (x - v)‖ = 1 ∧ v + ‖x - v‖ • ‖x - v‖⁻¹ • (x - v) = x := by
  constructor
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne']
  · rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]; abel

/-- the new part lies over the parts exposed at the smaller radius -/
theorem diff_subset (S : Finset V3) {r t : ℝ} (hr : 0 < r) :
    ballUnion S t \ ballUnion S r ⊆ ⋃ v ∈ S, (fun x => x + -v) ⁻¹' shell (expo S r v) r t := by
  rintro x ⟨h1, h2⟩
  simp only [ballUnion, mem_iUnion, mem_closedBall, exists_prop, not_exists, not_and, not_le] at h1 h2
  obtain ⟨v₀, hv₀, hx⟩ := h1
  obtain ⟨v, hv, hmin⟩ := S.exists_min_image (fun w => dist x w) ⟨v₀, hv₀⟩
  have hd : r < ‖x - v‖ := by rw [← dist_eq_norm]; exact h2 v hv
  obtain ⟨p1, p2⟩ := polar (hr.trans hd)
  refine mem_biUnion hv ?_
  rw [mem_preimage, ← sub_eq_add_neg]
  refine ⟨hd, by rw [← dist_eq_norm]; exact (hmin v₀ hv₀).trans hx, fun w hw hwv => ?_⟩
  have hs := hr.trans hd
  have hm := hmin w hw
  have hpos : 0 < ‖w - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hwv)
  have q := dist_sq v w (‖x - v‖⁻¹ • (x - v)) ‖x - v‖ p1
  rw [p2] at q
  rw [dist_eq_norm x v] at hm
  have hm2 : ‖x - v‖ ^ 2 ≤ dist x w ^ 2 := by gcongr
  rw [lt_div_iff₀ (by positivity)]
  generalize ⟪‖x - v‖⁻¹ • (x - v), w - v⟫ = i at *
  have h3 : 2 * ‖x - v‖ * i ≤ ‖w - v‖ ^ 2 := by linarith
  have h4 := pow_pos hpos 2
  rcases le_or_gt i 0 with h | h
  · nlinarith
  · nlinarith

/-- the parts exposed at the larger radius lie in the new part, without overlap -/
theorem subset_diff (S : Finset V3) {r t : ℝ} (hr : 0 < r) :
    ⋃ v ∈ S, (fun x => x + -v) ⁻¹' shell (expo S t v) r t ⊆ ballUnion S t \ ballUnion S r := by
  intro x hx
  simp only [mem_iUnion, mem_preimage, exists_prop, ← sub_eq_add_neg] at hx
  obtain ⟨v, hv, h1, h2, h3⟩ := hx
  obtain ⟨p1, p2⟩ := polar (hr.trans h1)
  have h4 := expo_anti S v (hr.trans h1) h2 h3
  constructor
  · exact mem_biUnion hv (by rwa [mem_closedBall, dist_eq_norm])
  · simp only [ballUnion, mem_iUnion, mem_closedBall, exists_prop, not_exists, not_and, not_le]
    intro w hw
    by_cases hwv : w = v
    · rwa [hwv, dist_eq_norm]
    · have := (lt_dist_iff (hr.trans h1) p1).2 (h4 w hw hwv)
      rw [p2] at this
      exact h1.trans this

theorem shells_disjoint (S : Finset V3) {r t : ℝ} (hr : 0 < r) :
    (S : Set V3).PairwiseDisjoint fun v => (fun x => x + -v) ⁻¹' shell (expo S t v) r t := by
  have key : ∀ v ∈ S, ∀ w ∈ S, w ≠ v → ∀ x, x + -v ∈ shell (expo S t v) r t → ‖x - v‖ < dist x w := by
    intro v _ w hw hwv x hx
    rw [← sub_eq_add_neg] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    obtain ⟨p1, p2⟩ := polar (hr.trans h1)
    have := (lt_dist_iff (hr.trans h1) p1).2 (expo_anti S v (hr.trans h1) h2 h3 w hw hwv)
    rwa [p2] at this
  intro v hv w hw hvw
  refine Set.disjoint_left.2 fun x h1 h2 => ?_
  have a := key v hv w hw hvw.symm x h1
  have b := key w hw v hv hvw x h2
  rw [dist_eq_norm] at a b
  linarith

theorem shell_translate (O : Set V3) (v : V3) (a b : ℝ) :
    volume.real ((fun x => x + -v) ⁻¹' shell O a b) = volume.real (shell O a b) := by
  rw [measureReal_def, measureReal_def, measure_preimage_add_right]

/-- the volume gained is between the two sums of exposed areas -/
theorem volume_sub (S : Finset V3) {r t : ℝ} (hr : 0 < r) (h : r ≤ t) :
    (t ^ 3 - r ^ 3) / 3 * ∑ v ∈ S, sphereArea.real (exposed S t v)
        ≤ volume.real (ballUnion S t) - volume.real (ballUnion S r) ∧
      volume.real (ballUnion S t) - volume.real (ballUnion S r)
        ≤ (t ^ 3 - r ^ 3) / 3 * ∑ v ∈ S, sphereArea.real (exposed S r v) := by
  rw [← measureReal_sdiff (ballUnion_mono S h) (measurableSet_ballUnion S r) (ballUnion_ne_top S t)]
  have e : ∀ s, 0 < s → ∀ v, (t ^ 3 - r ^ 3) / 3 * sphereArea.real (exposed S s v)
      = volume.real ((fun x => x + -v) ⁻¹' shell (expo S s v) r t) := fun s hs v => by
    rw [shell_translate, shell_volume (isOpen_expo S s v) hr h, exposed_eq S hs]
  have fin : volume (ballUnion S t \ ballUnion S r) ≠ ⊤ :=
    ((measure_mono sdiff_subset).trans_lt (ballUnion_ne_top S t).lt_top).ne
  have fs : ∀ s v, volume ((fun x => x + -v) ⁻¹' shell (expo S s v) r t) ≠ ⊤ := fun s v => by
    rw [measure_preimage_add_right]; exact shell_ne_top _ _ _
  have fu : ∀ s, volume (⋃ v ∈ S, (fun x => x + -v) ⁻¹' shell (expo S s v) r t) ≠ ⊤ := fun s =>
    ((measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun v _ => (fs s v).lt_top)).ne
  constructor
  · rw [Finset.mul_sum, Finset.sum_congr rfl fun v _ => e t (hr.trans_le h) v,
      ← measureReal_biUnion_finset (shells_disjoint S hr)
        (fun v _ => measurable_add_const (-v) (measurableSet_shell (isOpen_expo S t v) r t))
        (fun v _ => fs t v)]
    exact measureReal_mono (subset_diff S hr) fin
  · rw [Finset.mul_sum, Finset.sum_congr rfl fun v _ => e r hr v]
    exact (measureReal_mono (diff_subset S hr) (fu r)).trans (measureReal_biUnion_finset_le _ _)

/-- **The boundary area is the right derivative of the volume in the radius.** -/
theorem hasDerivWithinAt_volume (S : Finset V3) {r : ℝ} (hr : 0 < r) :
    HasDerivWithinAt (fun t => volume.real (ballUnion S t)) (boundaryArea S r) (Ici r) r := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  have c : Tendsto (fun t : ℝ => (t ^ 2 + t * r + r ^ 2) / 3) (𝓝[>] r) (𝓝 (r ^ 2)) := by
    have : ContinuousAt (fun t : ℝ => (t ^ 2 + t * r + r ^ 2) / 3) r := by fun_prop
    have := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi r))
    convert this using 2; ring
  have s1 : Tendsto (fun t => (t ^ 2 + t * r + r ^ 2) / 3 * ∑ v ∈ S, sphereArea.real (exposed S t v))
      (𝓝[>] r) (𝓝 (boundaryArea S r)) :=
    c.mul (tendsto_finsetSum _ fun v _ => tendsto_exposed S v hr)
  have s2 : Tendsto (fun t => (t ^ 2 + t * r + r ^ 2) / 3 * ∑ v ∈ S, sphereArea.real (exposed S r v))
      (𝓝[>] r) (𝓝 (boundaryArea S r)) := c.mul tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' s1 s2 ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with t ht <;>
    have ht' : 0 < t - r := sub_pos.2 ht <;>
    obtain ⟨h1, h2⟩ := volume_sub S hr (le_of_lt ht)
  · rw [slope_def_field, le_div_iff₀ ht']; linarith
  · rw [slope_def_field, div_le_iff₀ ht']; linarith

end Cons
end KeplerHand
