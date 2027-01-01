module

public import KeplerHand.Contracts.ConsArea
public import KeplerHand.VolCells.Cyl

/-! Lemma 24.1: area on the sphere in polar coordinates about a point `b₀`. The region of the
points `u` with `cot (angle from b₀) ≥ c(ψ)`, `ψ` the direction of `u` seen from `b₀`, has area
`∫ (1 - cos R(ψ)) dψ`, `cot R = c`. -/

@[expose] public section

open Real Set MeasureTheory
open scoped ENNReal RealInnerProductSpace Pointwise
namespace KeplerHand.Cons.Exposed
noncomputable section

theorem mset_and {X : Type*} [MeasurableSpace X] {p q : X → Prop} (hp : MeasurableSet {x | p x})
    (hq : MeasurableSet {x | q x}) : MeasurableSet {x | p x ∧ q x} := by
  convert hp.inter hq using 1; ext; simp

/-- the radial integral, for a half opening `R` with `cot R = c ≥ 0` -/
theorem radial {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * volume {t : ℝ | c * r ≤ t ∧ t ^ 2 + r ^ 2 < 1} =
      ENNReal.ofReal ((1 - c / √(1 + c ^ 2)) / 3) := by
  have hp : 0 < 1 + c ^ 2 := by positivity
  have hs := Real.sqrt_pos.2 hp
  have hq := Real.sq_sqrt hp.le
  set r₀ := 1 / √(1 + c ^ 2) with hr0
  have hr0p : 0 < r₀ := by positivity
  have hr0s : r₀ ^ 2 * (1 + c ^ 2) = 1 := by rw [hr0, div_pow, hq]; field_simp
  have hr01 : r₀ ≤ 1 := by nlinarith [sq_nonneg (c * r₀)]
  let R : Set (ℝ × ℝ) := {p | c * p.2 ≤ p.1 ∧ p.1 ^ 2 + p.2 ^ 2 < 1}
  have hR : MeasurableSet R :=
    mset_and (measurableSet_le (f := fun p : ℝ × ℝ => c * p.2) (g := fun p => p.1) (by fun_prop)
      (by fun_prop)) (measurableSet_lt (f := fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2)
      (g := fun _ => 1) (by fun_prop) (by fun_prop))
  have h1 := Vol.slice_vol hR (measurableSet_Ioc (a := -π) (b := π)) subset_rfl
  have h2 := Vol.slice_vol_ftc hR (measurableSet_Ioc (a := -π) (b := π)) subset_rfl hr0p.le
    (fun r => √(1 - r ^ 2) - c * r) (fun r => -(1 - r ^ 2) * √(1 - r ^ 2) / 3 - c * r ^ 3 / 3)
    (by fun_prop) (by fun_prop) ?_ ?_ ?_ ?_
  · rw [h1, Real.volume_Ioc] at h2
    have h3 := (ENNReal.mul_left_inj (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top).1 h2
    refine h3.trans ?_
    congr 1
    have e : √(1 - r₀ ^ 2) = c * r₀ := by
      rw [show 1 - r₀ ^ 2 = (c * r₀) ^ 2 by linear_combination -hr0s, Real.sqrt_sq (by positivity)]
    simp only [e]
    rw [div_eq_mul_one_div c, ← hr0]
    simp
    linear_combination (c * r₀ / 3) * hr0s - (2 * c * r₀ / 3) * hr0s + (c*r₀/3) * hr0s
  · intro r hr
    have h : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hs := Real.sqrt_pos.2 h
    have hq := Real.sq_sqrt h.le
    have d1 : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-(2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_sub 1
    have d := (((d1.neg).mul (d1.sqrt h.ne')).div_const 3).sub
      (((hasDerivAt_pow 3 r).const_mul c).div_const 3)
    refine d.congr_deriv ?_
    simp only [Pi.neg_apply]
    field_simp
    push_cast; ring_nf; rw [hq]; ring
  · intro r hr
    have : c * r ≤ √(1 - r ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      have : r ^ 2 ≤ r₀ ^ 2 := by have := hr.1; have := hr.2; gcongr
      nlinarith [sq_nonneg c]
    linarith
  · intro r hr
    have h : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have : {t : ℝ | (t, r) ∈ R} = Ico (c * r) √(1 - r ^ 2) := by
      ext t
      simp only [R, mem_ofPred_eq, mem_Ico]
      refine and_congr_right fun ht => ?_
      have : 0 ≤ t := (mul_nonneg hc hr.1.le).trans ht
      rw [Real.lt_sqrt this]; constructor <;> intro <;> linarith
    rw [this, Real.volume_Ico]
  · intro r hr hr'
    have : {t : ℝ | (t, r) ∈ R} = ∅ := by
      ext t
      simp only [R, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro ht
      have h1 : (c * r) ^ 2 ≤ t ^ 2 := by have := mul_nonneg hc hr.le; gcongr
      have h2 : r₀ ^ 2 ≤ r ^ 2 := by gcongr
      nlinarith [sq_nonneg c]
    rw [this, measure_empty]

/-- the slice of the cone over a point at radius `r` in direction `ψ` -/
def slice (x r : ℝ) : ℝ≥0∞ := volume {t : ℝ | x * r ≤ t ∧ t ^ 2 + r ^ 2 < 1}

theorem radial_slice {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * slice c r =
      ENNReal.ofReal ((1 - c / √(1 + c ^ 2)) / 3) := by
  simp only [slice]; exact radial hc

theorem slice_meas {c : ℝ → ℝ} (hc : Continuous c) :
    Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * slice (c p.2) p.1 := by
  have hm2 : MeasurableSet
      {q : ℝ × (ℝ × ℝ) | c q.2.2 * q.2.1 ≤ q.1 ∧ q.1 ^ 2 + q.2.1 ^ 2 < 1} :=
    mset_and (measurableSet_le (f := fun q : ℝ × (ℝ × ℝ) => c q.2.2 * q.2.1) (g := fun q => q.1)
      (by fun_prop) (by fun_prop)) (measurableSet_lt
      (f := fun q : ℝ × (ℝ × ℝ) => q.1 ^ 2 + q.2.1 ^ 2) (g := fun _ => 1) (by fun_prop) (by fun_prop))
  exact (ENNReal.measurable_ofReal.comp measurable_fst).mul (measurable_measure_prodMk_right hm2)

theorem cone_slice {c : ℝ → ℝ} (hc : Continuous c) {I : Set ℝ} (hI : MeasurableSet I) :
    volume {p : ℝ × ℂ | Complex.arg p.2 ∈ I ∧
        (c (Complex.arg p.2) * ‖p.2‖ ≤ p.1 ∧ p.1 ^ 2 + ‖p.2‖ ^ 2 < 1)} =
      ∫⁻ ζ : ℂ, I.indicator (fun ψ => slice (c ψ) ‖ζ‖) (Complex.arg ζ) := by
  have ha : Measurable fun p : ℝ × ℂ => c (Complex.arg p.2) :=
    hc.measurable.comp (Complex.measurable_arg.comp measurable_snd)
  have hm : MeasurableSet
      {p : ℝ × ℂ | c (Complex.arg p.2) * ‖p.2‖ ≤ p.1 ∧ p.1 ^ 2 + ‖p.2‖ ^ 2 < 1} :=
    mset_and (measurableSet_le (f := fun p : ℝ × ℂ => c (Complex.arg p.2) * ‖p.2‖) (g := fun p => p.1)
      (ha.mul measurable_snd.norm) measurable_fst) (measurableSet_lt
      (f := fun p : ℝ × ℂ => p.1 ^ 2 + ‖p.2‖ ^ 2) (g := fun _ => 1)
      ((measurable_fst.pow_const 2).add (measurable_snd.norm.pow_const 2)) measurable_const)
  have hm' := mset_and (p := fun p : ℝ × ℂ => Complex.arg p.2 ∈ I)
    ((Complex.measurable_arg.comp measurable_snd) hI) hm
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hm']
  refine lintegral_congr fun ζ => ?_
  by_cases h : Complex.arg ζ ∈ I
  · rw [indicator_of_mem h]; simp only [slice, preimage_ofPred_eq, h, true_and]
  · rw [indicator_of_notMem h]; simp only [preimage_ofPred_eq, h, false_and]; simp

theorem cone_polar (c : ℝ → ℝ) (I : Set ℝ) :
    ∫⁻ ζ : ℂ, I.indicator (fun ψ => slice (c ψ) ‖ζ‖) (Complex.arg ζ) =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
        I.indicator (fun ψ => ENNReal.ofReal p.1 * slice (c ψ) p.1) p.2 := by
  rw [← Complex.lintegral_comp_polarCoord_symm]
  refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
  have hp1 : 0 < p.1 := hp.1
  have harg : Complex.arg (Complex.polarCoord.symm p) = p.2 := by
    rw [Complex.polarCoord_symm_apply, Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_mul_cos_add_sin_mul_I hp1 ⟨hp.2.1, hp.2.2.le⟩
  simp only [harg, Complex.norm_polarCoord_symm, abs_of_pos hp1, smul_eq_mul]
  by_cases h : p.2 ∈ I <;> simp [h]

/-- volume of the cone over the region -/
theorem cone_vol {c : ℝ → ℝ} (hc : Continuous c) (h0 : ∀ ψ, 0 ≤ c ψ) {I : Set ℝ}
    (hI : MeasurableSet I) :
    volume {p : ℝ × ℂ | Complex.arg p.2 ∈ I ∧
        (c (Complex.arg p.2) * ‖p.2‖ ≤ p.1 ∧ p.1 ^ 2 + ‖p.2‖ ^ 2 < 1)} =
      ∫⁻ ψ in Ioo (-π) π ∩ I, ENNReal.ofReal ((1 - c ψ / √(1 + c ψ ^ 2)) / 3) := by
  have hm : Measurable fun p : ℝ × ℝ =>
      I.indicator (fun ψ => ENNReal.ofReal p.1 * slice (c ψ) p.1) p.2 := by
    have := (slice_meas hc).indicator (measurable_snd hI)
    convert this using 1
    ext p; by_cases h : p.2 ∈ I <;> simp [h]
  rw [cone_slice hc hI, cone_polar, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_symm _ hm.aemeasurable, inter_comm, ← setLIntegral_indicator hI]
  refine lintegral_congr fun ψ => ?_
  by_cases h : ψ ∈ I
  · simp only [indicator_of_mem h]; rw [radial_slice (h0 ψ)]
  · simp only [indicator_of_notMem h]; simp

/-- the direction coordinate and the height of `u` in the frame `B` -/
def zc (B : OrthonormalBasis (Fin 3) ℝ V3) (u : V3) : ℂ := ⟨⟪B 1, u⟫, ⟪B 2, u⟫⟩

theorem cylMap_inner (B : OrthonormalBasis (Fin 3) ℝ V3) (p : ℝ × ℂ) :
    ⟪B 0, Vol.cylMap 0 B p⟫ = p.1 ∧ zc B (Vol.cylMap 0 B p) = p.2 := by
  have h := B.orthonormal
  have o (i j) (hij : i ≠ j) : ⟪B i, B j⟫ = 0 := h.2 hij
  have n (i) : ⟪B i, B i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.1 i]; norm_num
  constructor
  · simp [Vol.cylMap, inner_add_right, inner_smul_right, o]
  · apply Complex.ext <;> simp [zc, Vol.cylMap, inner_add_right, inner_smul_right, o]

theorem norm_sq_frame (B : OrthonormalBasis (Fin 3) ℝ V3) (u : V3) :
    ‖u‖ ^ 2 = ⟪B 0, u⟫ ^ 2 + ‖zc B u‖ ^ 2 := by
  have h := B.sum_sq_norm_inner_right u
  rw [Fin.sum_univ_three] at h
  rw [← h, Complex.sq_norm, Complex.normSq_mk]
  simp only [Real.norm_eq_abs, sq_abs, zc]; ring

/-- the region of the sphere seen from `B 0` under `cot (distance) ≥ c(direction)` -/
def region (B : OrthonormalBasis (Fin 3) ℝ V3) (c : ℝ → ℝ) : Set (Metric.sphere (0 : V3) 1) :=
  {u | c (Complex.arg (zc B u)) * ‖zc B u‖ ≤ ⟪B 0, (u : V3)⟫}

/-- the part of the region with directions in `I` -/
def sector (B : OrthonormalBasis (Fin 3) ℝ V3) (c : ℝ → ℝ) (I : Set ℝ) :
    Set (Metric.sphere (0 : V3) 1) :=
  {u | Complex.arg (zc B u) ∈ I ∧ c (Complex.arg (zc B u)) * ‖zc B u‖ ≤ ⟪B 0, (u : V3)⟫}

/-- area of a sector in polar coordinates: `∫_I (1 - cos R(ψ)) dψ` -/
theorem sector_area (B : OrthonormalBasis (Fin 3) ℝ V3) {c : ℝ → ℝ} (hc : Continuous c)
    (h0 : ∀ ψ, 0 ≤ c ψ) {I : Set ℝ} (hI : MeasurableSet I) :
    sphereArea.real (sector B c I) =
      ∫ ψ in Ioo (-π) π ∩ I, (1 - c ψ / √(1 + c ψ ^ 2)) := by
  have mz : Measurable (zc B) := by
    have : zc B = fun u => ((⟪B 1, u⟫ : ℝ) : ℂ) + ((⟪B 2, u⟫ : ℝ) : ℂ) * Complex.I := by
      funext u; apply Complex.ext <;> simp [zc]
    rw [this]; fun_prop
  have mE : MeasurableSet {x : V3 | Complex.arg (zc B x) ∈ I ∧
      c (Complex.arg (zc B x)) * ‖zc B x‖ ≤ ⟪B 0, x⟫} :=
    mset_and ((Complex.measurable_arg.comp mz) hI)
      (measurableSet_le ((hc.measurable.comp (Complex.measurable_arg.comp mz)).mul mz.norm)
      (by fun_prop))
  have hm : MeasurableSet (sector B c I) := measurable_subtypeVal mE
  have zs (r : ℝ) (x : V3) : zc B (r • x) = (r : ℂ) * zc B x := by
    apply Complex.ext <;> simp [zc, inner_smul_right]
  have hhom {r : ℝ} (hr : 0 < r) (x : V3) : (Complex.arg (zc B (r • x)) ∈ I ∧
      c (Complex.arg (zc B (r • x))) * ‖zc B (r • x)‖ ≤ ⟪B 0, r • x⟫) ↔
      (Complex.arg (zc B x) ∈ I ∧ c (Complex.arg (zc B x)) * ‖zc B x‖ ≤ ⟪B 0, x⟫) := by
    rw [zs, Complex.arg_ofReal_mul hr, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      inner_smul_right, mul_left_comm, mul_le_mul_iff_right₀ hr]
  have hcone : (Ioo (0 : ℝ) 1 • ((↑) '' sector B c I : Set V3)) =
      {x : V3 | (Complex.arg (zc B x) ∈ I ∧ c (Complex.arg (zc B x)) * ‖zc B x‖ ≤ ⟪B 0, x⟫) ∧
        ‖x‖ ^ 2 < 1} \ {0} := by
    ext x
    simp only [mem_smul, mem_image, mem_sdiff, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
      have hn : ‖(u : V3)‖ = 1 := by simp
      refine ⟨⟨(hhom hr.1 _).2 hu, ?_⟩, ?_⟩
      · rw [norm_smul, hn, Real.norm_eq_abs, abs_of_pos hr.1]; nlinarith [hr.1, hr.2]
      · exact smul_ne_zero hr.1.ne' (norm_ne_zero_iff.1 (by rw [hn]; norm_num))
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hx := norm_pos_iff.2 h3
      refine ⟨‖x‖, ⟨hx, by nlinarith⟩, ‖x‖⁻¹ • x, ⟨⟨‖x‖⁻¹ • x, ?_⟩, ?_, rfl⟩, ?_⟩
      · simp [norm_smul, hx.ne']
      · exact (hhom (inv_pos.2 hx) x).2 h1
      · rw [smul_inv_smul₀ hx.ne']
  have key : sphereArea (sector B c I) =
      3 * ∫⁻ ψ in Ioo (-π) π ∩ I, ENNReal.ofReal ((1 - c ψ / √(1 + c ψ ^ 2)) / 3) := by
    rw [sphereArea, Measure.toSphere_apply' _ hm, hcone, measure_sdiff_null (measure_singleton _),
      ← cone_vol hc h0 hI, ← (Vol.cylPreserving 0 B).measure_preimage]
    · congr 1
      · simp
      · congr 1; ext p
        have := norm_sq_frame B (Vol.cylMap 0 B p)
        simp only [mem_preimage, mem_ofPred_eq, this, (cylMap_inner B p).1, (cylMap_inner B p).2,
          and_assoc]
    · exact (mset_and mE (measurableSet_lt (f := fun x : V3 => ‖x‖ ^ 2) (g := fun _ => 1)
        (by fun_prop) (by fun_prop))).nullMeasurableSet
  have hF : Continuous fun ψ => 1 - c ψ / √(1 + c ψ ^ 2) :=
    continuous_const.sub (hc.div (by fun_prop) fun ψ => (Real.sqrt_pos.2 (by positivity)).ne')
  have hF0 : ∀ ψ, 0 ≤ (1 - c ψ / √(1 + c ψ ^ 2)) / 3 := by
    intro ψ
    have : c ψ / √(1 + c ψ ^ 2) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.2 (by positivity))]
      exact Real.le_sqrt_of_sq_le (by linarith)
    linarith
  rw [Measure.real, key, ENNReal.toReal_mul, ← ofReal_integral_eq_lintegral_ofReal,
    ENNReal.toReal_ofReal (integral_nonneg hF0), integral_div]
  · simp; ring
  · exact ((hF.div_const 3).integrableOn_Icc (a := -π) (b := π)).mono_set
      (inter_subset_left.trans Ioo_subset_Icc_self)
  · exact Filter.Eventually.of_forall hF0

/-- area in polar coordinates: `|E| = ∫ (1 - cos R(ψ)) dψ` -/
theorem region_area (B : OrthonormalBasis (Fin 3) ℝ V3) {c : ℝ → ℝ} (hc : Continuous c)
    (h0 : ∀ ψ, 0 ≤ c ψ) :
    sphereArea.real (region B c) = ∫ ψ in (-π)..π, (1 - c ψ / √(1 + c ψ ^ 2)) := by
  have h := sector_area B hc h0 MeasurableSet.univ
  have e : sector B c univ = region B c := by ext u; simp [sector, region]
  rw [← e, h, inter_univ, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo]

end
end KeplerHand.Cons.Exposed
