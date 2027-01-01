module

public import KeplerHand.VolCells.Defs

/-! Cylindrical coordinates for the edge angles of Chapter 23, section 1 (used for the cells of
type 2 and for the dihedral angles of tetrahedra).

`cylPreserving`: the coordinates `(t, ζ) ↦ A + t b₀ + Re ζ b₁ + Im ζ b₂` preserve volume, because an
orthonormal basis does and `ℂ` carries the product measure.
`slice_vol`: polar coordinates in `ℂ` and Fubini give the volume of a rotation invariant set cut by
a set `I` of angles as `|I| ∫ r · (length of the slice at radius r) dr`; the axis `ζ = 0` and the
angle `π` are null.
`cylWedge`: comparing a general `I` with the full circle, the volume is proportional to `|I|`.
`slice_vol_ftc`: the same radial integral evaluated by the fundamental theorem of calculus. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal
namespace KeplerHand.Vol
noncomputable section

theorem cylPreserving : CylPreserving := by
  intro A b
  have h1 : MeasurePreserving (Prod.map (id : ℝ → ℝ) Complex.measurableEquivPi)
      (volume : Measure (ℝ × ℂ)) (volume : Measure (ℝ × (Fin 2 → ℝ))) :=
    (MeasurePreserving.id volume).prod Complex.volume_preserving_equiv_pi
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have h3 := PiLp.volume_preserving_toLp (Fin 3)
  have h4 := b.measurePreserving_repr_symm
  have h5 := measurePreserving_add_left (volume : Measure V3) A
  have h := h5.comp (h4.comp (h3.comp (h2.comp h1)))
  convert h using 1
  funext p
  simp only [cylMap, Function.comp, add_assoc]
  congr 1
  rw [← b.sum_repr_symm, Fin.sum_univ_three]
  have e2 (x : ℝ) (f : Fin 2 → ℝ) : (Fin.cons x f : Fin 3 → ℝ) 2 = f 1 := rfl
  have e1 (x : ℝ) (f : Fin 2 → ℝ) : (Fin.cons x f : Fin 3 → ℝ) 1 = f 0 := rfl
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, add_assoc, e1, e2]

theorem meas_slice {R : Set (ℝ × ℝ)} (hR : MeasurableSet R) :
    Measurable fun r : ℝ => volume {t : ℝ | (t, r) ∈ R} :=
  measurable_measure_prodMk_right hR

theorem meas_wedge {R : Set (ℝ × ℝ)} {I : Set ℝ} (hR : MeasurableSet R) (hI : MeasurableSet I) :
    MeasurableSet {t : ℝ × ℂ | (t.1, ‖t.2‖) ∈ R ∧ Complex.arg t.2 ∈ I} := by
  have h1 : Measurable fun t : ℝ × ℂ => (t.1, ‖t.2‖) := by fun_prop
  have h2 : Measurable fun t : ℝ × ℂ => Complex.arg t.2 :=
    Complex.measurable_arg.comp measurable_snd
  exact (h1 hR).inter (h2 hI)

theorem slice_vol {R : Set (ℝ × ℝ)} {I : Set ℝ} (hR : MeasurableSet R) (hI : MeasurableSet I)
    (hsub : I ⊆ Set.Ioc (-Real.pi) Real.pi) :
    volume {t : ℝ × ℂ | (t.1, ‖t.2‖) ∈ R ∧ Complex.arg t.2 ∈ I} =
      (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * volume {t : ℝ | (t, r) ∈ R}) * volume I := by
  have e1 : volume {t : ℝ × ℂ | (t.1, ‖t.2‖) ∈ R ∧ Complex.arg t.2 ∈ I} =
      ∫⁻ z : ℂ, volume {t : ℝ | (t, ‖z‖) ∈ R} * I.indicator 1 (Complex.arg z) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm (meas_wedge hR hI)]
    refine lintegral_congr fun z => ?_
    by_cases h : Complex.arg z ∈ I <;> simp [h]
  have e2 : volume I = ∫⁻ x in Set.Ioo (-Real.pi) Real.pi, I.indicator 1 x := by
    rw [setLIntegral_congr Ioo_ae_eq_Ioc, lintegral_indicator_one hI, Measure.restrict_apply hI,
      Set.inter_eq_left.2 hsub]
  rw [e1, ← Complex.lintegral_comp_polarCoord_symm, e2,
    ← lintegral_prod_mul (by exact (ENNReal.measurable_ofReal.mul (meas_slice hR)).aemeasurable)
      ((measurable_one.indicator hI).aemeasurable), Measure.prod_restrict]
  refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
  have hp1 : 0 < p.1 := hp.1
  have ha : Complex.arg (Complex.polarCoord.symm p) = p.2 := by
    rw [Complex.polarCoord_symm_apply, Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_mul_cos_add_sin_mul_I hp1 ⟨hp.2.1, hp.2.2.le⟩
  simp only [ha, Complex.norm_polarCoord_symm, abs_of_pos hp1, smul_eq_mul, mul_assoc]

theorem cylWedge : CylWedge := by
  intro R I hR hI hsub
  have h := slice_vol hR (measurableSet_Ioc (a := -Real.pi) (b := Real.pi)) subset_rfl
  have e : {t : ℝ × ℂ | (t.1, ‖t.2‖) ∈ R ∧ Complex.arg t.2 ∈ Set.Ioc (-Real.pi) Real.pi} =
      {t : ℝ × ℂ | (t.1, ‖t.2‖) ∈ R} := by
    ext t; simp [Complex.neg_pi_lt_arg, Complex.arg_le_pi]
  rw [e, Real.volume_Ioc, show Real.pi - -Real.pi = 2 * Real.pi by ring] at h
  rw [h, slice_vol hR hI hsub]
  ring

theorem slice_vol_ftc {R : Set (ℝ × ℝ)} {I : Set ℝ} (hR : MeasurableSet R) (hI : MeasurableSet I)
    (hsub : I ⊆ Set.Ioc (-Real.pi) Real.pi) {r₀ : ℝ} (h0 : 0 ≤ r₀) (h F : ℝ → ℝ)
    (hh : ContinuousOn h (Set.Icc 0 r₀)) (hF : ContinuousOn F (Set.Icc 0 r₀))
    (hd : ∀ r ∈ Set.Ioo 0 r₀, HasDerivAt F (r * h r) r) (hpos : ∀ r ∈ Set.Ioo 0 r₀, 0 ≤ h r)
    (hs : ∀ r ∈ Set.Ioo 0 r₀, volume {t : ℝ | (t, r) ∈ R} = ENNReal.ofReal (h r))
    (hz : ∀ r, 0 < r → r₀ < r → volume {t : ℝ | (t, r) ∈ R} = 0) :
    volume {t : ℝ × ℂ | (t.1, ‖t.2‖) ∈ R ∧ Complex.arg t.2 ∈ I} =
      ENNReal.ofReal (F r₀ - F 0) * volume I := by
  rw [slice_vol hR hI hsub]
  congr 1
  have hc : ContinuousOn (fun r => r * h r) (Set.Icc 0 r₀) := continuousOn_id.mul hh
  have hi : IntervalIntegrable (fun r => r * h r) volume 0 r₀ :=
    ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le h0])
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0 hF hd hi,
    intervalIntegral.integral_of_le h0,
    integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal
      ((hc.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun r hr =>
        mul_nonneg hr.1.le (hpos r hr)))]
  have u : Set.Ioi (0 : ℝ) = Set.Ioc 0 r₀ ∪ Set.Ioi r₀ := (Set.Ioc_union_Ioi_eq_Ioi h0).symm
  rw [u, lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl),
    ← setLIntegral_congr Ioo_ae_eq_Ioc]
  have z : ∫⁻ r in Set.Ioi r₀, ENNReal.ofReal r * volume {t : ℝ | (t, r) ∈ R} = 0 := by
    rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi, lintegral_zero]
    intro r hr
    simp [hz r (h0.trans_lt hr) hr]
  rw [z, add_zero]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  simp only [hs r hr, ENNReal.ofReal_mul hr.1.le]

end
end KeplerHand.Vol
