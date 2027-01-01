module

public import KeplerHand.MixedSquare.Integral

/-! Chapter 12 (`MixedSquare.tex`): the angles.

* `phiS_deriv`, `psiS`: `F³ ∂ₛ∂ᵣ(α₁, α₂, α₃) = (Tt - v, Tv - t, 1 - T²)`.
* `mean_ge`, `mean_ge_*`, `mean_le`: `𝔼(ZΩ) ≥ .85 𝔼Z` for `Z = 1, X, Y, m-X, m-Y`, and `𝔼Ω ≤ 1.8`.
  Means are written as integrals over `[0,s] × [0,r]`, that is, multiplied by `s r`.
* `angle_integral`: the angle contribution is `𝔼(Ω(C + LX + NY))`.
* `angle_lower`: the bound `.85 (C + (Ls+Nr)/2) + .95 min(0, P)`. -/

@[expose] public section

namespace KeplerHand.MixedSquare
open Real

noncomputable def angS (W₁ W₂ W₃ a X Y : ℝ) : ℝ :=
  W₁ * ang (11 / 27 - X) (11 / 27 - Y) (1 - a) + W₂ * ang (11 / 27 - Y) (1 - a) (11 / 27 - X)
    + W₃ * ang (1 - a) (11 / 27 - X) (11 / 27 - Y)

noncomputable def phiS (W₁ W₂ W₃ a X Y : ℝ) : ℝ :=
  ((-W₁ * ((1 - a) - (11 / 27 - X) * (11 / 27 - Y)) - W₃ * ((11 / 27 - X) - (1 - a) * (11 / 27 - Y)))
    / (1 - (11 / 27 - Y) ^ 2) + W₂) / √(Dg a X Y)
noncomputable def psiS (W₁ W₂ W₃ a X Y : ℝ) : ℝ :=
  (W₁ * ((1 - a) * (11 / 27 - X) - (11 / 27 - Y)) + W₂ * ((1 - a) * (11 / 27 - Y) - (11 / 27 - X))
    + W₃ * (1 - (1 - a) ^ 2)) * (1 / √(Dg a X Y) ^ 3)

section
variable {a : ℝ} (ha : 0.37 ≤ a) (ha' : a ≤ 0.5) {X Y : ℝ}
  (h0 : 0 ≤ X) (h1 : X ≤ mm) (k0 : 0 ≤ Y) (k1 : Y ≤ mm)
include ha ha' h0 h1 k0 k1

theorem triDots : TriDots (11 / 27 - X) (11 / 27 - Y) (1 - a) := by
  unfold mm at h1 k1
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    Dg_pos ha ha' h0 h1 k0 k1⟩

theorem angS_deriv (hAD : AngDeriv) (W₁ W₂ W₃ : ℝ) :
    HasDerivAt (fun Y => angS W₁ W₂ W₃ a X Y) (phiS W₁ W₂ W₃ a X Y) Y := by
  have t := triDots ha ha' h0 h1 k0 k1
  have dv : HasDerivAt (fun Y : ℝ => 11 / 27 - Y) (-1) Y := by
    simpa using (hasDerivAt_id Y).const_sub (11 / 27)
  have dt : HasDerivAt (fun _ : ℝ => 11 / 27 - X) 0 Y := hasDerivAt_const _ _
  have dT : HasDerivAt (fun _ : ℝ => 1 - a) 0 Y := hasDerivAt_const _ _
  have a1 := hAD _ _ _ _ _ _ Y dt dv dT t
  have a2 := hAD _ _ _ _ _ _ Y dv dT dt t.rot
  have a3 := hAD _ _ _ _ _ _ Y dT dt dv t.rot.rot
  have := ((a1.const_mul W₁).add (a2.const_mul W₂)).add (a3.const_mul W₃)
  refine this.congr_deriv ?_
  have hp := Dg_pos ha ha' h0 h1 k0 k1
  have e1 : gramD (11 / 27 - X) (11 / 27 - Y) (1 - a) = Dg a X Y := rfl
  have e2 : gramD (11 / 27 - Y) (1 - a) (11 / 27 - X) = Dg a X Y := gramD_rot _ _ _
  have e3 : gramD (1 - a) (11 / 27 - X) (11 / 27 - Y) = Dg a X Y := by
    rw [← gramD_rot, ← gramD_rot, gramD_rot]; exact gramD_rot _ _ _ ▸ e2
  rw [e1, e2, e3]
  have hF : √(Dg a X Y) ≠ 0 := (sqrt_pos.2 hp).ne'
  have hv : 1 - (11 / 27 - Y) ^ 2 ≠ 0 := by
    have := t.lo₂; have := t.hi₂; nlinarith
  unfold phiS
  generalize √(Dg a X Y) = F at hF
  generalize 11 / 27 - Y = v at hv
  field_simp; ring

theorem phiS_deriv (W₁ W₂ W₃ : ℝ) :
    HasDerivAt (fun X => phiS W₁ W₂ W₃ a X Y) (psiS W₁ W₂ W₃ a X Y) X := by
  have t := triDots ha ha' h0 h1 k0 k1
  have hp := Dg_pos ha ha' h0 h1 k0 k1
  have hF : 0 < √(Dg a X Y) := sqrt_pos.2 hp
  have hv : 1 - (11 / 27 - Y) ^ 2 ≠ 0 := by
    have := t.lo₂; have := t.hi₂; nlinarith
  have dD : HasDerivAt (fun X => Dg a X Y) (2 * ((11 / 27 - X) - (1 - a) * (11 / 27 - Y))) X := by
    have := polyD (Dg a 0 Y) (2 * (11 / 27) - 2 * (1 - a) * (11 / 27 - Y)) (-1) 0 0 X
    convert this using 1
    · funext X; unfold Dg gramD; ring
    · ring
  have dF := dD.sqrt hp.ne'
  have dn : HasDerivAt (fun X : ℝ => (-W₁ * ((1 - a) - (11 / 27 - X) * (11 / 27 - Y))
      - W₃ * ((11 / 27 - X) - (1 - a) * (11 / 27 - Y))) / (1 - (11 / 27 - Y) ^ 2) + W₂)
      ((-W₁ * (11 / 27 - Y) + W₃) / (1 - (11 / 27 - Y) ^ 2)) X := by
    have := polyD ((-W₁ * ((1 - a) - 11 / 27 * (11 / 27 - Y))
      - W₃ * (11 / 27 - (1 - a) * (11 / 27 - Y))) / (1 - (11 / 27 - Y) ^ 2) + W₂)
      ((-W₁ * (11 / 27 - Y) + W₃) / (1 - (11 / 27 - Y) ^ 2)) 0 0 0 X
    convert this using 1
    · funext X; ring
    · ring
  refine (dn.div dF hF.ne').congr_deriv ?_
  unfold psiS
  have hs : √(Dg a X Y) ^ 2 = 1 - (1 - a) ^ 2 - (11 / 27 - Y) ^ 2 - (11 / 27 - X) ^ 2
      + 2 * (11 / 27 - X) * (11 / 27 - Y) * (1 - a) := by
    rw [sq_sqrt hp.le]; unfold Dg gramD; ring
  generalize √(Dg a X Y) = F at hF hs
  have hF' := hF.ne'
  generalize 11 / 27 - Y = v at *
  generalize 11 / 27 - X = t at *
  field_simp
  linear_combination ((-W₁ * v + W₃)) * hs
end

/-- `Ω = a D^{-3/2}` -/
noncomputable def Om (a X Y : ℝ) : ℝ := a * (1 / √(Dg a X Y) ^ 3)

theorem affine_cont (e0 ex ey : ℝ) : Continuous fun p : ℝ × ℝ => e0 + ex * p.1 + ey * p.2 := by
  fun_prop

theorem Dg_cont (a : ℝ) : Continuous fun p : ℝ × ℝ => Dg a p.1 p.2 := by
  unfold Dg gramD; fun_prop

section
variable {a s r : ℝ} (ha : 0.37 ≤ a) (ha' : a ≤ 0.5) (hs' : s ≤ mm) (hr' : r ≤ mm)
include ha ha' hs' hr'

theorem Om_cont : ContinuousOn (fun p : ℝ × ℝ => Om a p.1 p.2) (Rect s r) := by
  unfold Om
  refine continuousOn_const.mul (continuousOn_const.div ((Dg_cont a).sqrt.pow 3).continuousOn ?_)
  intro p hp
  exact (pow_pos (sqrt_pos.2 (Dg_pos ha ha' hp.1.1 (hp.1.2.trans hs') hp.2.1 (hp.2.2.trans hr'))) 3).ne'

theorem lin_cont (e0 ex ey : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => (e0 + ex * p.1 + ey * p.2) * Om a p.1 p.2) (Rect s r) :=
  ContinuousOn.mul (affine_cont e0 ex ey).continuousOn (Om_cont ha ha' hs' hr')

/-- the mean of `ZΩ`, `Z = e0 + ex X + ey Y`, times `s r` -/
theorem lin_int (e0 ex ey : ℝ) :
    ∫ p in Rect s r, (e0 + ex * p.1 + ey * p.2) * Om a p.1 p.2 =
      e0 * (∫ p in Rect s r, Om a p.1 p.2) + ex * (∫ p in Rect s r, p.1 * Om a p.1 p.2)
        + ey * (∫ p in Rect s r, p.2 * Om a p.1 p.2) := by
  have c0 := rect_int (Om_cont ha ha' hs' hr')
  have c1 : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => p.1 * Om a p.1 p.2) (Rect s r) :=
    rect_int (continuous_fst.continuousOn.mul (Om_cont ha ha' hs' hr'))
  have c2 : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => p.2 * Om a p.1 p.2) (Rect s r) :=
    rect_int (continuous_snd.continuousOn.mul (Om_cont ha ha' hs' hr'))
  have c01 : MeasureTheory.IntegrableOn
      (fun p : ℝ × ℝ => e0 * Om a p.1 p.2 + ex * (p.1 * Om a p.1 p.2)) (Rect s r) :=
    (c0.const_mul e0).add (c1.const_mul ex)
  have e : ∀ p : ℝ × ℝ, (e0 + ex * p.1 + ey * p.2) * Om a p.1 p.2 =
      (e0 * Om a p.1 p.2 + ex * (p.1 * Om a p.1 p.2)) + ey * (p.2 * Om a p.1 p.2) := by
    intro p; ring
  simp only [e]
  rw [MeasureTheory.integral_add c01 (c2.const_mul ey),
    MeasureTheory.integral_add (c0.const_mul e0) (c1.const_mul ex), MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

omit ha' hs' hr' in
theorem Om_nonneg (X Y : ℝ) : 0 ≤ Om a X Y := by unfold Om; positivity

/-- Jensen's inequality for `D^{-3/2}` with the density `Z / 𝔼Z`, by the tangent line at the
weighted mean `μ = 𝔼(ZD)/𝔼Z`; then `μ ≤ D₀` gives `𝔼(ZΩ) ≥ .85 𝔼Z` -/
theorem mean_ge (e0 ex ey : ℝ)
    (hZ : ∀ X Y, 0 ≤ X → X ≤ s → 0 ≤ Y → Y ≤ r → 0 ≤ e0 + ex * X + ey * Y)
    (hD : ∫ p in Rect s r, (e0 + ex * p.1 + ey * p.2) * Dg a p.1 p.2 ≤
      D0 a * ∫ p in Rect s r, (e0 + ex * p.1 + ey * p.2)) :
    0.85 * ∫ p in Rect s r, (e0 + ex * p.1 + ey * p.2) ≤
      ∫ p in Rect s r, (e0 + ex * p.1 + ey * p.2) * Om a p.1 p.2 := by
  have k85 := kap_ge ha ha'
  have hD0 := D0_pos ha ha'
  have a0 : 0 ≤ a := by linarith
  have i1 : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => e0 + ex * p.1 + ey * p.2) (Rect s r) :=
    rect_int (affine_cont e0 ex ey).continuousOn
  have i2 : MeasureTheory.IntegrableOn
      (fun p : ℝ × ℝ => (e0 + ex * p.1 + ey * p.2) * Dg a p.1 p.2) (Rect s r) :=
    rect_int (ContinuousOn.mul (affine_cont e0 ex ey).continuousOn (Dg_cont a).continuousOn)
  have z : ∀ p ∈ Rect s r, 0 ≤ e0 + ex * p.1 + ey * p.2 :=
    fun p hp => hZ p.1 p.2 hp.1.1 hp.1.2 hp.2.1 hp.2.2
  have Zp : 0 ≤ ∫ p in Rect s r, (e0 + ex * p.1 + ey * p.2) :=
    MeasureTheory.setIntegral_nonneg rect_meas z
  rcases eq_or_lt_of_le Zp with h0 | Zpos
  · rw [← h0, mul_zero]
    exact MeasureTheory.setIntegral_nonneg rect_meas
      fun p hp => mul_nonneg (z p hp) (Om_nonneg ha _ _)
  have mlow : 0.28 * ∫ p in Rect s r, (e0 + ex * p.1 + ey * p.2) ≤
      ∫ p in Rect s r, (e0 + ex * p.1 + ey * p.2) * Dg a p.1 p.2 := by
    rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.setIntegral_mono_on (i1.const_mul _) i2 rect_meas
    intro p hp
    have := Dg_ge ha ha' hp.1.1 (hp.1.2.trans hs') hp.2.1 (hp.2.2.trans hr')
    nlinarith [z p hp]
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (∫ p in Rect s r, (e0 + ex * p.1 + ey * p.2) * Dg a p.1 p.2) /
    ∫ p in Rect s r, (e0 + ex * p.1 + ey * p.2) := ⟨_, rfl⟩
  have μ0 : 0 < μ := by rw [hμ]; apply div_pos _ Zpos; nlinarith
  have μ1 : μ ≤ D0 a := by rw [hμ, div_le_iff₀ Zpos]; exact hD
  have eμ : (∫ p in Rect s r, (e0 + ex * p.1 + ey * p.2) * Dg a p.1 p.2) =
      μ * ∫ p in Rect s r, (e0 + ex * p.1 + ey * p.2) := by rw [hμ]; field_simp
  have low : ∫ p in Rect s r, (a * (1 / √μ ^ 3) * 2.5 * (e0 + ex * p.1 + ey * p.2)
      - a * (1 / √μ ^ 3) * 1.5 / μ * ((e0 + ex * p.1 + ey * p.2) * Dg a p.1 p.2)) ≤
      ∫ p in Rect s r, (e0 + ex * p.1 + ey * p.2) * Om a p.1 p.2 := by
    apply MeasureTheory.setIntegral_mono_on ((i1.const_mul _).sub (i2.const_mul _))
      (rect_int (lin_cont ha ha' hs' hr' e0 ex ey)) rect_meas
    intro p hp
    have hE := Dg_pos ha ha' hp.1.1 (hp.1.2.trans hs') hp.2.1 (hp.2.2.trans hr')
    have o := tangent (sqrt_pos.2 hE) (sqrt_pos.2 μ0)
    rw [sq_sqrt hE.le, sq_sqrt μ0.le] at o
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left o a0) (z p hp))
    simp only [Pi.sub_apply]; ring
  rw [MeasureTheory.integral_sub (i1.const_mul _) (i2.const_mul _), MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, eμ] at low
  have k : 0.85 ≤ a * (1 / √μ ^ 3) := by
    refine k85.trans ?_
    unfold kap
    have := sqrt_pos.2 μ0
    gcongr
  have e : a * (1 / √μ ^ 3) * 1.5 / μ * (μ * ∫ p in Rect s r, (e0 + ex * p.1 + ey * p.2)) =
      a * (1 / √μ ^ 3) * 1.5 * ∫ p in Rect s r, (e0 + ex * p.1 + ey * p.2) := by field_simp
  rw [e] at low
  nlinarith [mul_le_mul_of_nonneg_right k Zpos.le]

theorem mean_ge_one (hs : 0 ≤ s) (hr : 0 ≤ r) : 0.85 * (s * r) ≤ ∫ p in Rect s r, Om a p.1 p.2 := by
  have := mean_ge ha ha' hs' hr' 1 0 0 (fun _ _ _ _ _ _ => by norm_num) (by
    rw [int_ZD hs hr a, int_Z hs hr]
    have := mul_le_mul_of_nonneg_left (mean_core (μ := s / 2) (ν := r / 2) (p := s ^ 2 / 3)
      (q := r ^ 2 / 3) (by linarith) ha' (by nlinarith [sq_nonneg s]) (by nlinarith)) (mul_nonneg hs hr)
    unfold Gp; linarith)
  rw [int_Z hs hr] at this
  simpa using this

/-- `Z = X`: mean `2s/3`, variance `s²/18` -/
theorem mean_ge_X (hs : 0 ≤ s) (hr : 0 ≤ r) :
    0.85 * (s * r * (s / 2)) ≤ ∫ p in Rect s r, p.1 * Om a p.1 p.2 := by
  have := mean_ge ha ha' hs' hr' 0 1 0 (fun _ _ h _ _ _ => by simpa using h) (by
    rw [int_ZD hs hr a, int_Z hs hr]
    have := mul_le_mul_of_nonneg_left (mean_core (μ := 2 * s / 3) (ν := r / 2) (p := s ^ 2 / 2)
      (q := r ^ 2 / 3) (by linarith) ha' (by nlinarith [sq_nonneg s]) (by nlinarith))
      (mul_nonneg (mul_nonneg hs hr) (half_pos (by norm_num : (0 : ℝ) < 1)).le |> fun h => mul_nonneg h hs)
    unfold Gp; linarith)
  rw [int_Z hs hr] at this
  simpa using this

/-- `Z = s - X`: mean `s/3`, variance `s²/18` -/
theorem mean_ge_X' (hs : 0 ≤ s) (hr : 0 ≤ r) :
    0.85 * (s * r * (s / 2)) ≤
      s * (∫ p in Rect s r, Om a p.1 p.2) - ∫ p in Rect s r, p.1 * Om a p.1 p.2 := by
  have := mean_ge ha ha' hs' hr' s (-1) 0 (fun _ _ _ h _ _ => by linarith) (by
    rw [int_ZD hs hr a, int_Z hs hr]
    have := mul_le_mul_of_nonneg_left (mean_core (μ := s / 3) (ν := r / 2) (p := s ^ 2 / 6)
      (q := r ^ 2 / 3) (by linarith) ha' (by nlinarith [sq_nonneg s]) (by nlinarith))
      (mul_nonneg (mul_nonneg hs hr) (half_pos (by norm_num : (0 : ℝ) < 1)).le |> fun h => mul_nonneg h hs)
    unfold Gp; linarith)
  rw [int_Z hs hr, lin_int ha ha' hs' hr'] at this
  linarith

theorem mean_ge_Y (hs : 0 ≤ s) (hr : 0 ≤ r) :
    0.85 * (s * r * (r / 2)) ≤ ∫ p in Rect s r, p.2 * Om a p.1 p.2 := by
  have := mean_ge ha ha' hs' hr' 0 0 1 (fun _ _ _ _ h _ => by simpa using h) (by
    rw [int_ZD hs hr a, int_Z hs hr]
    have := mul_le_mul_of_nonneg_left (mean_core (μ := 2 * r / 3) (ν := s / 2) (p := r ^ 2 / 2)
      (q := s ^ 2 / 3) (by linarith) ha' (by nlinarith [sq_nonneg r]) (by nlinarith))
      (mul_nonneg (mul_nonneg hs hr) (half_pos (by norm_num : (0 : ℝ) < 1)).le |> fun h => mul_nonneg h hr)
    unfold Gp; linarith)
  rw [int_Z hs hr] at this
  simpa using this

theorem mean_ge_Y' (hs : 0 ≤ s) (hr : 0 ≤ r) :
    0.85 * (s * r * (r / 2)) ≤
      r * (∫ p in Rect s r, Om a p.1 p.2) - ∫ p in Rect s r, p.2 * Om a p.1 p.2 := by
  have := mean_ge ha ha' hs' hr' r 0 (-1) (fun _ _ _ _ _ h => by linarith) (by
    rw [int_ZD hs hr a, int_Z hs hr]
    have := mul_le_mul_of_nonneg_left (mean_core (μ := r / 3) (ν := s / 2) (p := r ^ 2 / 6)
      (q := s ^ 2 / 3) (by linarith) ha' (by nlinarith [sq_nonneg r]) (by nlinarith))
      (mul_nonneg (mul_nonneg hs hr) (half_pos (by norm_num : (0 : ℝ) < 1)).le |> fun h => mul_nonneg h hr)
    unfold Gp; linarith)
  rw [int_Z hs hr, lin_int ha ha' hs' hr'] at this
  linarith

omit hs' hr' in
/-- `Ω` is convex in the first gap, on segments from `0` -/
theorem Om_convex_X {X Y θ : ℝ} (hX : 0 ≤ X) (hX' : X ≤ mm) (hY : 0 ≤ Y) (hY' : Y ≤ mm) (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) : Om a (θ * X) Y ≤ (1 - θ) * Om a 0 Y + θ * Om a X Y := by
  have a0 : 0 ≤ a := by linarith
  have mp : 0 ≤ mm := hX.trans hX'
  have := mul_le_mul_of_nonneg_left (cube_convex (Dg_pos ha ha' le_rfl mp hY hY')
    (Dg_pos ha ha' hX hX' hY hY') h0 h1 (Dg_concave0 a X Y θ h0 h1)) a0
  unfold Om; linarith

omit ha ha' hs' hr' in
theorem Om_symm (a X Y : ℝ) : Om a X Y = Om a Y X := by unfold Om; rw [Dg_symm]

/-- the rectangle mean scaled to the unit square, as a function of the side lengths -/
noncomputable def rmean (a s r : ℝ) : ℝ := ∫ p in Rect 1 1, Om a (s * p.1) (r * p.2)

theorem rmean_cont (hs : 0 ≤ s) (hr : 0 ≤ r) :
    ContinuousOn (fun p : ℝ × ℝ => Om a (s * p.1) (r * p.2)) (Rect 1 1) := by
  refine (Om_cont ha ha' hs' hr').comp (f := fun p : ℝ × ℝ => (s * p.1, r * p.2))
    (Continuous.continuousOn (by fun_prop)) ?_
  intro p hp
  exact ⟨⟨mul_nonneg hs hp.1.1, mul_le_of_le_one_right hs hp.1.2⟩,
    ⟨mul_nonneg hr hp.2.1, mul_le_of_le_one_right hr hp.2.2⟩⟩

/-- the rectangle mean is convex in the first side length -/
theorem rmean_convex_s (hs : 0 ≤ s) (hr : 0 ≤ r) :
    rmean a s r ≤ (1 - s / mm) * rmean a 0 r + s / mm * rmean a mm r := by
  have hm : (0 : ℝ) < mm := by unfold mm; norm_num
  have t0 : 0 ≤ s / mm := by positivity
  have t1 : s / mm ≤ 1 := (div_le_one hm).2 hs'
  have i0 := rect_int (rmean_cont ha ha' hm.le hr' le_rfl hr)
  have i1 := rect_int (rmean_cont ha ha' le_rfl hr' hm.le hr)
  unfold rmean
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_add (i0.const_mul _) (i1.const_mul _)]
  apply MeasureTheory.setIntegral_mono_on (rect_int (rmean_cont ha ha' hs' hr' hs hr))
    ((i0.const_mul _).add (i1.const_mul _)) rect_meas
  intro p hp
  have := Om_convex_X ha ha' (X := mm * p.1) (Y := r * p.2) (mul_nonneg hm.le hp.1.1)
    (mul_le_of_le_one_right hm.le hp.1.2) (mul_nonneg hr hp.2.1)
    ((mul_le_of_le_one_right hr hp.2.2).trans hr') t0 t1
  rw [show s / mm * (mm * p.1) = s * p.1 by field_simp] at this
  simp only [Pi.add_apply, zero_mul]; exact this

/-- the rectangle mean is convex in the second side length -/
theorem rmean_convex_r (hs : 0 ≤ s) (hr : 0 ≤ r) :
    rmean a s r ≤ (1 - r / mm) * rmean a s 0 + r / mm * rmean a s mm := by
  have hm : (0 : ℝ) < mm := by unfold mm; norm_num
  have t0 : 0 ≤ r / mm := by positivity
  have t1 : r / mm ≤ 1 := (div_le_one hm).2 hr'
  have i0 := rect_int (rmean_cont ha ha' hs' hm.le hs le_rfl)
  have i1 := rect_int (rmean_cont ha ha' hs' le_rfl hs hm.le)
  unfold rmean
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_add (i0.const_mul _) (i1.const_mul _)]
  apply MeasureTheory.setIntegral_mono_on (rect_int (rmean_cont ha ha' hs' hr' hs hr))
    ((i0.const_mul _).add (i1.const_mul _)) rect_meas
  intro p hp
  have := Om_convex_X ha ha' (X := mm * p.2) (Y := s * p.1) (mul_nonneg hm.le hp.2.1)
    (mul_le_of_le_one_right hm.le hp.2.2) (mul_nonneg hs hp.1.1)
    ((mul_le_of_le_one_right hs hp.1.2).trans hs') t0 t1
  rw [show r / mm * (mm * p.2) = r * p.2 by field_simp, Om_symm a (r * p.2), Om_symm a 0,
    Om_symm a (mm * p.2)] at this
  simp only [Pi.add_apply, zero_mul]; exact this

/-- the mean over a rectangle is at most the average over its four corners -/
theorem rmean_corners (hs : 0 ≤ s) (hr : 0 ≤ r) :
    rmean a s r ≤ (Om a 0 0 + Om a s 0 + Om a 0 r + Om a s r) / 4 := by
  have hm : (0 : ℝ) ≤ mm := hs.trans hs'
  have b := int_bil (s := 1) (r := 1) zero_le_one zero_le_one (Om a 0 0) (Om a s 0 - Om a 0 0)
    (Om a 0 r - Om a 0 0) (Om a s r - Om a s 0 - Om a 0 r + Om a 0 0)
  have : rmean a s r ≤ ∫ q in Rect 1 1, (Om a 0 0 + (Om a s 0 - Om a 0 0) * q.1
      + (Om a 0 r - Om a 0 0) * q.2 + (Om a s r - Om a s 0 - Om a 0 r + Om a 0 0) * (q.1 * q.2)) := by
    apply MeasureTheory.setIntegral_mono_on (rect_int (rmean_cont ha ha' hs' hr' hs hr))
      (rect_int (Continuous.continuousOn (by fun_prop))) rect_meas
    intro p hp
    have hy0 := mul_nonneg hr hp.2.1
    have hy1 := (mul_le_of_le_one_right hr hp.2.2).trans hr'
    have c := Om_convex_X ha ha' hs hs' hy0 hy1 hp.1.1 hp.1.2
    have c0 := Om_convex_X ha ha' hr hr' (le_refl 0) hm hp.2.1 hp.2.2
    have c1 := Om_convex_X ha ha' hr hr' hs hs' hp.2.1 hp.2.2
    rw [mul_comm p.1 s] at c
    rw [mul_comm p.2 r, Om_symm a _ 0, Om_symm a r 0] at c0
    rw [mul_comm p.2 r, Om_symm a _ s, Om_symm a 0 s, Om_symm a r s] at c1
    have d0 := mul_le_mul_of_nonneg_left c0 (sub_nonneg.2 hp.1.2)
    have d1 := mul_le_mul_of_nonneg_left c1 hp.1.1
    linarith
  rw [b] at this
  refine this.trans (le_of_eq ?_); ring

/-- `𝔼Ω ≤ 1.8`: by convexity take side lengths `0, m`; then average over the four corners, of which
at most half are unequal -/
theorem mean_le (hs : 0 ≤ s) (hr : 0 ≤ r) : ∫ p in Rect s r, Om a p.1 p.2 ≤ 1.8 * (s * r) := by
  have hm : (0 : ℝ) < mm := by unfold mm; norm_num
  have o00 : Om a 0 0 < 1.13 := (corner00 ha ha').2
  have o11 : Om a mm mm < 1.13 := (corner11 ha ha').2
  have o01 : Om a 0 mm < 2.4 := (corner01 ha ha').2
  have o10 : Om a mm 0 < 2.4 := by rw [Om_symm]; exact o01
  have r00 := rmean_corners ha ha' hm.le hm.le (le_refl 0) (le_refl 0)
  have r10 := rmean_corners ha ha' (le_refl mm) hm.le hm.le (le_refl 0)
  have r01 := rmean_corners ha ha' hm.le (le_refl mm) (le_refl 0) hm.le
  have r11 := rmean_corners ha ha' (le_refl mm) (le_refl mm) hm.le hm.le
  have conv : ∀ {A B θ : ℝ}, 0 ≤ θ → θ ≤ 1 → A ≤ 1.8 → B ≤ 1.8 → (1 - θ) * A + θ * B ≤ 1.8 := by
    intro A B θ h0 h1 hA hB
    nlinarith [mul_le_mul_of_nonneg_left hA (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left hB h0]
  have x0 : 0 ≤ s / mm := by positivity
  have x1 : s / mm ≤ 1 := (div_le_one hm).2 hs'
  have y0 : 0 ≤ r / mm := by positivity
  have y1 : r / mm ≤ 1 := (div_le_one hm).2 hr'
  have k0 : rmean a 0 r ≤ 1.8 := (rmean_convex_r ha ha' hm.le hr' le_rfl hr).trans
    (conv y0 y1 (by linarith) (by linarith))
  have k1 : rmean a mm r ≤ 1.8 := (rmean_convex_r ha ha' le_rfl hr' hm.le hr).trans
    (conv y0 y1 (by linarith) (by linarith))
  have k : rmean a s r ≤ 1.8 := (rmean_convex_s ha ha' hs' hr' hs hr).trans (conv x0 x1 k0 k1)
  rw [rect_scale hs hr (Om_cont ha ha' hs' hr'), mul_comm 1.8]
  exact mul_le_mul_of_nonneg_left k (mul_nonneg hs hr)

/-- the angle contribution is `𝔼(Ω(C + LX + NY))` -/
theorem angle_integral (hAD : AngDeriv) (hs : 0 ≤ s) (hr : 0 ≤ r) {W₁ W₂ W₃ C L N : ℝ}
    (hC : C = (2 - a) * W₃ - 11 / 27 * (W₁ + W₂))
    (hL : a * L = W₂ - (1 - a) * W₁) (hN : a * N = W₁ - (1 - a) * W₂) :
    ∫ p in Rect s r, (C + L * p.1 + N * p.2) * Om a p.1 p.2 =
      angS W₁ W₂ W₃ a s r - angS W₁ W₂ W₃ a s 0 - angS W₁ W₂ W₃ a 0 r + angS W₁ W₂ W₃ a 0 0 := by
  have e : ∀ x y, psiS W₁ W₂ W₃ a x y = (C + L * x + N * y) * Om a x y := by
    intro x y
    unfold psiS Om; rw [hC]
    linear_combination (-(x * (1 / √(Dg a x y) ^ 3))) * hL - (y * (1 / √(Dg a x y) ^ 3)) * hN
  rw [← mixed_integral (h := angS W₁ W₂ W₃ a) (φ := phiS W₁ W₂ W₃ a) (ψ := psiS W₁ W₂ W₃ a) hs hr
    (fun x hx y hy => angS_deriv ha ha' hx.1 (hx.2.trans hs') hy.1 (hy.2.trans hr') hAD _ _ _)
    (fun x hx y hy => phiS_deriv ha ha' hx.1 (hx.2.trans hs') hy.1 (hy.2.trans hr') _ _ _) ?_ ?_]
  · simp only [e]
  · intro x hx
    unfold phiS
    have n1 : Continuous fun y : ℝ => -W₁ * ((1 - a) - (11 / 27 - x) * (11 / 27 - y))
        - W₃ * ((11 / 27 - x) - (1 - a) * (11 / 27 - y)) := by fun_prop
    have n2 : Continuous fun y : ℝ => 1 - (11 / 27 - y) ^ 2 := by fun_prop
    refine ContinuousOn.div (ContinuousOn.add (n1.continuousOn.div n2.continuousOn ?_)
      continuousOn_const) ((Dg_cont a).sqrt.comp (Continuous.prodMk_right x)).continuousOn ?_
    · intro y hy
      have h2 := hy.2.trans hr'
      have h1 := hy.1
      unfold mm at h2
      have h3 : 0 < (1 - (11 / 27 - y)) * (1 + (11 / 27 - y)) := mul_pos (by linarith) (by linarith)
      exact (by linarith : (0 : ℝ) < 1 - (11 / 27 - y) ^ 2).ne'
    · intro y hy
      exact (sqrt_pos.2 (Dg_pos ha ha' hx.1 (hx.2.trans hs') hy.1 (hy.2.trans hr'))).ne'
  · simp only [e]; exact lin_cont ha ha' hs' hr' C L N
end

/-- The angle part, with the true `C, L, N` characterized by `hC hL hN`. -/
theorem angle_lower (hAD : AngDeriv) {a W₁ W₂ W₃ C L N s r : ℝ} (ha : 0.37 ≤ a) (ha' : a ≤ 0.5)
    (hC : C = (2 - a) * W₃ - 11 / 27 * (W₁ + W₂))
    (hL : a * L = W₂ - (1 - a) * W₁) (hN : a * N = W₁ - (1 - a) * W₂)
    (hs : 0 ≤ s) (hs' : s ≤ mm) (hr : 0 ≤ r) (hr' : r ≤ mm) :
    s * r * (0.85 * (C + (L * s + N * r) / 2)
        + 0.95 * min 0 (C - mm * (max (-L) 0 + max (-N) 0))) ≤
      angS W₁ W₂ W₃ a s r - angS W₁ W₂ W₃ a s 0 - angS W₁ W₂ W₃ a 0 r + angS W₁ W₂ W₃ a 0 0 := by
  rw [← angle_integral ha ha' hs' hr' hAD hs hr hC hL hN, lin_int ha ha' hs' hr']
  have b1 := mean_ge_one ha ha' hs' hr' hs hr
  have b2 := mean_le ha ha' hs' hr' hs hr
  have bX := mean_ge_X ha ha' hs' hr' hs hr
  have bX' := mean_ge_X' ha ha' hs' hr' hs hr
  have bY := mean_ge_Y ha ha' hs' hr' hs hr
  have bY' := mean_ge_Y' ha ha' hs' hr' hs hr
  generalize (∫ p in Rect s r, Om a p.1 p.2) = I at *
  generalize (∫ p in Rect s r, p.1 * Om a p.1 p.2) = IX at *
  generalize (∫ p in Rect s r, p.2 * Om a p.1 p.2) = IY at *
  have l0 : 0 ≤ max (-L) 0 := le_max_right _ _
  have n0 : 0 ≤ max (-N) 0 := le_max_right _ _
  have l1 : 0 ≤ L + max (-L) 0 := by have := le_max_left (-L) 0; linarith
  have n1 : 0 ≤ N + max (-N) 0 := by have := le_max_left (-N) 0; linarith
  generalize max (-L) 0 = l' at *
  generalize max (-N) 0 = n' at *
  -- `C + LX + NY = P + l'(m-X) + (L+l')X + n'(m-Y) + (N+n')Y`
  obtain ⟨P, hP⟩ : ∃ P, P = C - mm * (l' + n') := ⟨_, rfl⟩
  rw [← hP]
  have cP : s * r * (0.85 * P + 0.95 * min 0 P) ≤ P * I := by
    rcases le_total 0 P with h | h
    · rw [min_eq_left h]; nlinarith [mul_le_mul_of_nonneg_left b1 h]
    · rw [min_eq_right h]; nlinarith [mul_le_mul_of_nonpos_left b2 h]
  have mX : 0.85 * (s * r * (mm - s / 2)) ≤ mm * I - IX := by
    nlinarith [mul_le_mul_of_nonneg_left b1 (sub_nonneg.2 hs')]
  have mY : 0.85 * (s * r * (mm - r / 2)) ≤ mm * I - IY := by
    nlinarith [mul_le_mul_of_nonneg_left b1 (sub_nonneg.2 hr')]
  have t1 := mul_le_mul_of_nonneg_left mX l0
  have t2 := mul_le_mul_of_nonneg_left mY n0
  have t3 := mul_le_mul_of_nonneg_left bX l1
  have t4 := mul_le_mul_of_nonneg_left bY n1
  have hC' : C = P + mm * (l' + n') := by rw [hP]; ring
  rw [hC']
  linarith

end KeplerHand.MixedSquare
