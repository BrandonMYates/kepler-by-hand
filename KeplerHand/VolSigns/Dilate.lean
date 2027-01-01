module

public import KeplerHand.Contracts.VolCells

/-! Chapter 23, "Cutting the union": dilating by factors that tend down to one. -/

@[expose] public section

namespace KeplerHand
namespace Vol
open Real MeasureTheory Filter Topology
open scoped Pointwise

noncomputable section
open scoped Classical

/-- The dilated set. -/
def dil (t : ℝ) (S : Finset V3) : Finset V3 := S.image (fun v => t • v)

theorem dist_smul' {t : ℝ} (ht : 0 < t) (v w : V3) : dist (t • v) (t • w) = t * dist v w := by
  rw [dist_smul₀, Real.norm_of_nonneg ht.le]

theorem smul_inj {t : ℝ} (ht : 0 < t) : Function.Injective (fun v : V3 => t • v) :=
  smul_right_injective _ ht.ne'

theorem dil_sep {S : Finset V3} (h : Separated (S : Set V3)) {t : ℝ} (ht : 1 ≤ t) :
    Separated (dil t S : Set V3) := by
  have h0 : 0 < t := by linarith
  intro x hx y hy hne
  simp only [dil, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
  obtain ⟨v, hv, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  have := h hv hw (fun e => hne (by rw [e]))
  rw [dist_smul' h0]; nlinarith

/-- The factors at which `T` has circumradius `√2`. -/
def bad (T : Finset V3) : Set ℝ := {t | 0 < t ∧ T.Nonempty ∧
  AffineIndependent ℝ (fun v : T => (v : V3)) ∧
  ∃ c ∈ affineSpan ℝ (T : Set V3), ∀ v ∈ T, dist v c = √2 / t}

theorem bad_subsingleton (T : Finset V3) : (bad T).Subsingleton := by
  rintro s ⟨hs, hne, hi, c, hc, h⟩ t ⟨ht, -, -, d, hd, h'⟩
  have : Nonempty T := hne.to_subtype
  have hr : Set.range (fun v : T => (v : V3)) = (T : Set V3) := Subtype.range_coe
  obtain ⟨s0, -, hu⟩ := hi.existsUnique_dist_eq
  have e1 := hu ⟨c, √2 / s⟩ ⟨by rw [hr]; exact hc, by
    rintro _ ⟨v, rfl⟩; exact h v v.2⟩
  have e2 := hu ⟨d, √2 / t⟩ ⟨by rw [hr]; exact hd, by
    rintro _ ⟨v, rfl⟩; exact h' v v.2⟩
  have : √2 / s = √2 / t := congrArg EuclideanGeometry.Sphere.radius (e1.trans e2.symm)
  have h2 : √2 ≠ 0 := by positivity
  field_simp at this
  exact this.symm

theorem generic_dil {S : Finset V3} {t : ℝ} (ht : 0 < t) (h : ∀ T ⊆ S, t ∉ bad T) :
    Generic (dil t S) := by
  intro T' hT' hne hi c hc hd
  obtain ⟨T, hT, rfl⟩ := Finset.subset_image_iff.1 hT'
  refine h T hT ⟨ht, Finset.image_nonempty.1 hne, ?_, t⁻¹ • c, ?_, ?_⟩
  · let f : V3 →ᵃ[ℝ] V3 := (LinearMap.lsmul ℝ V3 t).toAffineMap
    let g : T ↪ (T.image (fun v => t • v) : Finset V3) :=
      ⟨fun v => ⟨t • v.1, Finset.mem_image_of_mem _ v.2⟩,
        fun v w e => Subtype.ext (smul_inj ht (congrArg Subtype.val e))⟩
    have h1 := hi.comp_embedding g
    exact AffineIndependent.of_comp f h1
  · have : ((T.image fun v => t • v : Finset V3) : Set V3) =
        (LinearMap.lsmul ℝ V3 t).toAffineMap '' (T : Set V3) := by
      rw [Finset.coe_image]; rfl
    rw [this, ← AffineSubspace.map_span] at hc
    obtain ⟨d, hd', rfl⟩ := hc
    have e : t⁻¹ • ((LinearMap.lsmul ℝ V3 t).toAffineMap d) = d := by
      change t⁻¹ • (t • d) = d
      rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rw [e]; exact hd'
  · intro v hv
    have := hd (t • v) (Finset.mem_image_of_mem _ hv)
    rw [show c = t • (t⁻¹ • c) by rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul],
      dist_smul' ht] at this
    rw [eq_div_iff ht.ne', mul_comm]; exact this

theorem eventually_generic (S : Finset V3) : ∀ᶠ t in 𝓝[>] (1 : ℝ), Generic (dil t S) := by
  have h : ∀ᶠ t in 𝓝[>] (1 : ℝ), ∀ T ∈ S.powerset, t ∉ bad T := by
    refine (Finset.eventually_all _).2 fun T _ => ?_
    have hfin : (bad T \ {1}).Finite := (bad_subsingleton T).finite.subset Set.sdiff_subset
    have := hfin.isClosed.isOpen_compl.mem_nhds (show (1 : ℝ) ∈ (bad T \ {1})ᶜ by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with t h1 h2 h3
    exact h1 ⟨h3, (ne_of_gt h2 : t ≠ 1)⟩
  filter_upwards [h, self_mem_nhdsWithin] with t h1 h2
  exact generic_dil (lt_trans one_pos h2) fun T hT => h1 T (Finset.mem_powerset.2 hT)

theorem dil_vol (S : Finset V3) {t : ℝ} (ht : 1 ≤ t) :
    (volume (⋃ v ∈ dil t S, Metric.ball v √2)).toReal ≤
      t ^ 3 * (volume (⋃ v ∈ S, Metric.ball v √2)).toReal := by
  have h0 : 0 < t := by linarith
  have hsub : (⋃ v ∈ dil t S, Metric.ball v √2) ⊆ t • ⋃ v ∈ S, Metric.ball v √2 := by
    refine Set.iUnion₂_subset fun v hv y hy => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    refine (Set.mem_smul_set_iff_inv_smul_mem₀ h0.ne' _ _).2 (Set.mem_iUnion₂.2 ⟨w, hw, ?_⟩)
    rw [Metric.mem_ball] at hy ⊢
    rw [show y = t • (t⁻¹ • y) by rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul],
      dist_smul' h0] at hy
    nlinarith [dist_nonneg (x := t⁻¹ • y) (y := w)]
  have hfin : volume (⋃ v ∈ S, Metric.ball v √2) ≠ ⊤ :=
    ((measure_biUnion_finset_le _ _).trans_lt
      (ENNReal.sum_lt_top.2 fun v _ => measure_ball_lt_top)).ne
  have h1 := measure_mono (μ := volume) hsub
  rw [Measure.addHaar_smul] at h1
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at h2
  simpa [abs_of_pos h0] using h2

/-- `(V)` for the dilates near one gives `(V)`. -/
theorem of_generic (h : ∀ S : Finset V3, Separated (S : Set V3) → Generic S →
    4 * √2 * S.card + π * k₂ * ∑ v ∈ S, deficit S v ≤
      (volume (⋃ v ∈ S, Metric.ball v √2)).toReal) : VolumeDeficit := by
  intro S hS
  let D : ℝ → ℝ := fun t => ∑ v ∈ S, (12 - ∑ w ∈ S.erase v, Lfun (t * dist w v / 2))
  have hD : Continuous D := by
    unfold D Lfun; fun_prop
  have hl : Tendsto (fun t => 4 * √2 * S.card + π * k₂ * D t) (𝓝[>] 1)
      (𝓝 (4 * √2 * S.card + π * k₂ * D 1)) :=
    ((by fun_prop : Continuous fun t => 4 * √2 * S.card + π * k₂ * D t).tendsto 1).mono_left
      nhdsWithin_le_nhds
  have hr : Tendsto (fun t : ℝ => t ^ 3 * (volume (⋃ v ∈ S, Metric.ball v √2)).toReal) (𝓝[>] 1)
      (𝓝 (1 ^ 3 * (volume (⋃ v ∈ S, Metric.ball v √2)).toReal)) :=
    ((by fun_prop : Continuous fun t : ℝ =>
      t ^ 3 * (volume (⋃ v ∈ S, Metric.ball v √2)).toReal).tendsto 1).mono_left nhdsWithin_le_nhds
  have hle := le_of_tendsto_of_tendsto hl hr (by
    filter_upwards [eventually_generic S, self_mem_nhdsWithin] with t hg ht
    have ht1 : 1 ≤ t := le_of_lt ht
    have h0 : 0 < t := by linarith
    refine le_trans (le_of_eq ?_) ((h _ (dil_sep hS ht1) hg).trans (dil_vol S ht1))
    have hinj := smul_inj h0
    unfold dil deficit D
    rw [Finset.card_image_of_injective _ hinj, Finset.sum_image fun a _ b _ e => hinj e]
    congr 2
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.image_erase hinj, Finset.sum_image fun a _ b _ e => hinj e]
    simp only [dist_smul' h0])
  simpa [D, deficit] using hle

end
end Vol
end KeplerHand
