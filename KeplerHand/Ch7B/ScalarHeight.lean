module

public import KeplerHand.Ch7B.ScalarQ
public import KeplerHand.Ch7B.ScalarY
public import KeplerHand.CircleCube

/-! Chapter 7, Section 4: the bounds `V_hh ≤ 25, 34, 68` on the three height intervals, stated as
convexity of `K/2 h² - V(h, θ)`. -/

@[expose] public section

open Real Set
namespace KeplerHand.Ch7B

/-- `∂V/∂h` -/
noncomputable def Vh (θ h : ℝ) : ℝ :=
  2.46 * (-Q1 h / h) + 1.79 * YhD h θ
    + 2.218 * (YhD h (insQ h - θ) + Y1 (1 / 3) h (insQ h - θ) * Q1 h)
    + 0.78 * (4 * h * (1 - sin θ ^ 2))
/-- `∂²V/∂h²` -/
noncomputable def Vhh (θ h : ℝ) : ℝ :=
  2.46 * (Q1 h / h ^ 2 - Q2 h / h) + 1.79 * YhhD h θ
    + 2.218 * (YhhD h (insQ h - θ) + YhxD h (insQ h - θ) * Q1 h
      + ((YhxD h (insQ h - θ) - curvJ (1 / 3) h (insQ h - θ) * Q1 h) * Q1 h
        + Y1 (1 / 3) h (insQ h - θ) * Q2 h))
    + 0.78 * (4 * (1 - sin θ ^ 2))

/-- the angles stay inside `(-π/2, π/2)` -/
theorem r_abs {h θ : ℝ} (a : 0.63 ≤ h) (b : h ≤ 0.834) (t0 : -0.4 ≤ θ) (t1 : θ ≤ 0.78) :
    |insQ h - θ| < π / 2 ∧ |θ| < π / 2 := by
  have := insQ_mono (by norm_num) a (by linarith)
  have := insQ_mono (by linarith) b (by norm_num)
  have := insQ_low; have := insQ_high; have := pi_gt_d2
  constructor <;> rw [abs_lt] <;> constructor <;> linarith

theorem hasDerivAt_r {h : ℝ} (θ : ℝ) (h0 : 0 < h) (h1 : h < 0.85) :
    HasDerivAt (fun h => insQ h - θ) (Q1 h) h := (hasDerivAt_insQ h0 h1).sub_const θ

theorem hasDerivAt_V {h θ : ℝ} (a : 0.63 ≤ h) (b : h ≤ 0.834) (t0 : -0.4 ≤ θ) (t1 : θ ≤ 0.78) :
    HasDerivAt (fun h => insV h θ) (Vh θ h) h := by
  have h0 : 0 < h := by linarith
  have h1 : h < 0.85 := by linarith
  obtain ⟨r1, r2⟩ := r_abs a b t0 t1
  have A := (hasDerivAt_first h0 h1).const_mul 2.46
  have B := (curve_Y h0 (by linarith) (cos_pos_of_abs r2) (hasDerivAt_const h θ)).const_mul 1.79
  have C := (curve_Y h0 (by linarith) (cos_pos_of_abs r1) (hasDerivAt_r θ h0 h1)).const_mul 2.218
  have s := hasDerivAt_pow 2 h
  have D := ((((s.const_mul 2).sub_const 1.5).add
    (((hasDerivAt_p h).const_mul 2).mul_const (sin θ ^ 2))).const_mul 0.78)
  refine ((((A.add B).add C).sub_const (3.46 * Astar)).add D).congr_deriv ?_
  unfold Vh; norm_num; ring

theorem hasDerivAt_Vh {h θ : ℝ} (a : 0.63 ≤ h) (b : h ≤ 0.834) (t0 : -0.4 ≤ θ) (t1 : θ ≤ 0.78) :
    HasDerivAt (Vh θ) (Vhh θ h) h := by
  have h0 : 0 < h := by linarith
  have h1 : h < 0.85 := by linarith
  obtain ⟨r1, r2⟩ := r_abs a b t0 t1
  have A := (hasDerivAt_first' h0 h1).const_mul 2.46
  have B := (curve_YhD h0 (by linarith) (cos_pos_of_abs r2) (hasDerivAt_const h θ)).const_mul 1.79
  have C := (curve_YhD h0 (by linarith) (cos_pos_of_abs r1) (hasDerivAt_r θ h0 h1))
  have E := (curve_Y1 h0 (by linarith) (cos_pos_of_abs r1) (hasDerivAt_r θ h0 h1)).mul (hasDerivAt_Q1 h0 h1)
  have D := (((hasDerivAt_id h).const_mul 4).mul_const (1 - sin θ ^ 2)).const_mul 0.78
  refine (((A.add B).add ((C.add E).const_mul 2.218)).add D).congr_deriv ?_
  unfold Vhh; ring

/-- `Y_x ≤ (2/h)^{1/3}`, its value at `x = 0` -/
theorem Y1_le {h x : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) (hx : |x| < π / 2) :
    Y1 (1 / 3) h x ≤ (2 / h) ^ (1 / 3 : ℝ) := by
  have h0 : 0 < h := by linarith
  have e0 : Y1 (1 / 3) h 0 = (2 / h) ^ (1 / 3 : ℝ) := by
    unfold Y1 circS
    have : 2 * h ^ 2 = 2 / h * h ^ 3 := by field_simp
    have k : ((h ^ 3 : ℝ)) ^ (1 / 3 : ℝ) = h := by
      rw [← rpow_natCast, ← rpow_mul h0.le]; norm_num
    simp only [sin_zero, mul_zero]
    norm_num
    norm_num at k
    rw [this, mul_rpow (by positivity) (by positivity), k]
    field_simp
  have even : Y1 (1 / 3) h x = Y1 (1 / 3) h |x| := by
    rcases abs_cases x with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
    unfold Y1
    rw [circS_neg, circB_neg, mul_neg 2 x, sin_neg]; ring_nf
  rw [even, ← e0]
  have anti : AntitoneOn (Y1 (1 / 3) h) (Ico 0 (π / 2)) := by
    have d : ∀ y ∈ Ico 0 (π / 2), HasDerivAt (Y1 (1 / 3) h) (-curvJ (1 / 3) h y) y := fun y hy =>
      hasDerivAt_Y1 h0 h1 (cos_pos_of_mem_Ioo ⟨by linarith [hy.1, pi_pos], hy.2⟩) _
    refine antitoneOn_of_deriv_nonpos (convex_Ico _ _)
      (fun y hy => (d y hy).continuousAt.continuousWithinAt)
      (fun y hy => (d y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have hy := interior_subset hy
    rw [(d y hy).deriv]
    linarith [curvJ_third_nonneg hh h1 hy.1 hy.2]
  exact anti ⟨le_rfl, by positivity⟩ ⟨abs_nonneg x, hx⟩ (abs_nonneg x)

/-- The last unit: `-2.218 J (q')² ≤ 1`, where `J = -Y_xx(h, r)`. It matters for `r < 0` only,
when `|r| < .081`, `h < .71` and `q' < 1.5`. -/
theorem unit_le {h θ : ℝ} (a : 0.63 ≤ h) (b : h ≤ 0.834) (t0 : -0.4 ≤ θ) (t1 : θ ≤ 0.78) :
    -(2.218 * curvJ (1 / 3) h (insQ h - θ) * Q1 h ^ 2) ≤ 1 := by
  have h0 : 0 < h := by linarith
  obtain ⟨r1, -⟩ := r_abs a b t0 t1
  rcases le_or_gt 0 (insQ h - θ) with r | r
  · have := curvJ_third_nonneg a (by linarith) r (abs_lt.1 r1).2
    have : 0 ≤ 2.218 * curvJ (1 / 3) h (insQ h - θ) * Q1 h ^ 2 := by positivity
    linarith
  · have hm : h < 0.71 := by
      by_contra hn
      have := insQ_mono (by norm_num) (not_lt.1 hn) (by linarith)
      linarith [insQ_mid]
    have q1 : Q1 h < 1.5 := (Q1_mono h0 hm.le (by norm_num)).trans_lt val_mid
    have q0 := Q1_pos h0 (by linarith)
    have ql := insQ_mono (by norm_num) a (by linarith)
    have l := insQ_low
    have pp := p_pos h0 (by linarith)
    have g : cubeG h (θ - insQ h) ≤ 0.193 := by
      refine (cubeG_mono a (by linarith) (by linarith) (by linarith : _ ≤ (0.3 : ℝ))
        (by linarith [pi_gt_three])).trans (le_trans ?_ circle_table.1)
      exact curvJ_third_div_anti (by norm_num) a (by linarith) (by norm_num) (by norm_num; linarith [pi_gt_three])
    have e : curvJ (1 / 3) h (insQ h - θ) = -(h * (1 - h ^ 2) * cubeG h (θ - insQ h)) := by
      rw [← curvJ_eq_cubeG h0 (by linarith), ← curvJ_neg]; ring_nf
    rw [e]
    have hp : h * (1 - h ^ 2) ≤ 0.4 := by nlinarith
    have hp0 : 0 < h * (1 - h ^ 2) := by positivity
    have k1 : h * (1 - h ^ 2) * cubeG h (θ - insQ h) ≤ 0.4 * 0.193 := by nlinarith
    have k2 : Q1 h ^ 2 ≤ 2.25 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 k1) (sq_nonneg (Q1 h))]

/-- The displayed bound for `V_hh`: upper endpoint `b` in the bracket and the derivatives of `q`,
lower endpoint `a` in the other denominators. -/
theorem Vhh_le {a b h θ w q₁ q₂ B K : ℝ} (ha : 0.63 ≤ a) (hb : b ≤ 0.834) (ah : a ≤ h) (hhb : h ≤ b)
    (t0 : -0.4 ≤ θ) (t1 : θ ≤ 0.78) (w1 : 1 ≤ w) (hw : w ^ 3 ≤ 2 / b)
    (hB0 : 0 ≤ B) (hB : 2.218 * w - 1.23 * w ^ 3 ≤ B) (h1 : Q1 b ≤ q₁) (h2 : Q2 b ≤ q₂)
    (hK : 3.12 + 4.008 * (1.26 / (3 * a ^ 2)) + 2.46 * (q₁ / a ^ 2) + 2 * 2.218 * 1.28 * q₁
      + B * q₂ + 1 ≤ K) : Vhh θ h ≤ K := by
  have a0 : 0 < a := by linarith
  have h0 : 0 < h := by linarith
  have hh : 0.63 ≤ h := ha.trans ah
  have hh' : h ≤ 0.834 := hhb.trans hb
  obtain ⟨r1, r2⟩ := r_abs hh hh' t0 t1
  have q1 := (Q1_mono h0 hhb (by linarith)).trans h1
  have q2 := (Q2_mono h0 hhb (by linarith)).trans h2
  have q10 := Q1_pos h0 (by linarith)
  have q20 := Q2_pos h0 (by linarith)
  have L : 1.26 / (3 * h ^ 2) ≤ 1.26 / (3 * a ^ 2) := by gcongr
  have y1 := (YhhD_le h0 (by linarith) r2).trans L
  have y2 := (YhhD_le h0 (by linarith) r1).trans L
  have x1 := (YhxD_lt h0 (by linarith) hh (cos_pos_of_abs r1)).le
  have X : YhxD h (insQ h - θ) * Q1 h ≤ 1.28 * q₁ := by nlinarith
  have F : Q1 h / h ^ 2 ≤ q₁ / a ^ 2 := by gcongr; exact q10.le.trans q1
  have U := unit_le hh hh' t0 t1
  have Br : (2.218 * Y1 (1 / 3) h (insQ h - θ) - 2.46 / h) * Q2 h ≤ B * q₂ := by
    have : 2.218 * Y1 (1 / 3) h (insQ h - θ) - 2.46 / h ≤ B := by
      linarith [Y1_le hh (by linarith) r1, bracket_le h0 hhb w1 hw]
    calc _ ≤ B * Q2 h := by gcongr
      _ ≤ _ := by gcongr
  have s := sq_nonneg (sin θ)
  have e : Vhh θ h = 2.46 * (Q1 h / h ^ 2) + 1.79 * YhhD h θ + 2.218 * YhhD h (insQ h - θ)
      + 2 * 2.218 * (YhxD h (insQ h - θ) * Q1 h)
      + -(2.218 * curvJ (1 / 3) h (insQ h - θ) * Q1 h ^ 2)
      + (2.218 * Y1 (1 / 3) h (insQ h - θ) - 2.46 / h) * Q2 h + 3.12 * (1 - sin θ ^ 2) := by
    unfold Vhh; ring
  rw [e]; linarith

theorem convex_of_Vhh {a b K θ : ℝ} (ha : 0.63 ≤ a) (hb : b ≤ 0.834) (t0 : -0.4 ≤ θ) (t1 : θ ≤ 0.78)
    (H : ∀ h ∈ Icc a b, Vhh θ h ≤ K) :
    ConvexOn ℝ (Icc a b) (fun h => K / 2 * h ^ 2 - insV h θ) := by
  have d1 : ∀ h ∈ Icc a b, HasDerivAt (fun h => K / 2 * h ^ 2 - insV h θ) (K * h - Vh θ h) h := by
    intro h hh
    refine (((hasDerivAt_pow 2 h).const_mul (K / 2)).sub
      (hasDerivAt_V (ha.trans hh.1) (hh.2.trans hb) t0 t1)).congr_deriv ?_
    norm_num; ring
  have d2 : ∀ h ∈ Icc a b, HasDerivAt (fun h => K * h - Vh θ h) (K - Vhh θ h) h := by
    intro h hh
    refine (((hasDerivAt_id h).const_mul K).sub
      (hasDerivAt_Vh (ha.trans hh.1) (hh.2.trans hb) t0 t1)).congr_deriv ?_
    ring
  exact convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b)
    (fun h hh => (d1 h hh).continuousAt.continuousWithinAt)
    (fun h hh => (d1 h (interior_subset hh)).hasDerivWithinAt)
    (fun h hh => (d2 h (interior_subset hh)).hasDerivWithinAt)
    (fun h hh => sub_nonneg.2 (H h (interior_subset hh)))

/-- `V_hh ≤ 25` on `[.63, .70]` -/
theorem height1 {θ : ℝ} (t0 : -0.4 ≤ θ) (t1 : θ ≤ 0.78) :
    ConvexOn ℝ (Icc 0.63 0.70) (fun h => 25 / 2 * h ^ 2 - insV h θ) :=
  convex_of_Vhh le_rfl (by norm_num) t0 t1 fun _ hh => Vhh_le (w := 1.418) (B := 0) le_rfl
    (by norm_num) hh.1 hh.2 t0 t1 (by norm_num) (by norm_num) le_rfl (by norm_num)
    vals_a.1 vals_a.2 (by norm_num)
/-- `V_hh ≤ 34` on `[.70, .77]` -/
theorem height2 {θ : ℝ} (t0 : -0.4 ≤ θ) (t1 : θ ≤ 0.78) :
    ConvexOn ℝ (Icc 0.70 0.77) (fun h => 34 / 2 * h ^ 2 - insV h θ) :=
  convex_of_Vhh (by norm_num) (by norm_num) t0 t1 fun _ hh => Vhh_le (w := 1.374) (B := 0)
    (by norm_num) (by norm_num) hh.1 hh.2 t0 t1 (by norm_num) (by norm_num) le_rfl (by norm_num)
    vals_b.1 vals_b.2 (by norm_num)
/-- `V_hh ≤ 68` on `[.77, .834]` -/
theorem height3 {θ : ℝ} (t0 : -0.4 ≤ θ) (t1 : θ ≤ 0.78) :
    ConvexOn ℝ (Icc 0.77 0.834) (fun h => 68 / 2 * h ^ 2 - insV h θ) :=
  convex_of_Vhh (by norm_num) le_rfl t0 t1 fun _ hh => Vhh_le (w := 1.3385) (B := 0.0193)
    (by norm_num) le_rfl hh.1 hh.2 t0 t1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    vals_c.1 vals_c.2 (by norm_num)

end KeplerHand.Ch7B
