module

public import KeplerHand.Ch7B.Defs
public import KeplerHand.CircleCube

/-! Chapter 7 ("The insertion"), Section 4 "A scalar inequality", "Second derivatives": the
derivatives of `Y(h, x) = Y_h(x)` in `h`.

In the notation of the text, `d = (2S)^{1/3}`, `s = sin β`, `c = cos β`, and
`c² = h² cos² x / S`, `s c = h sin x cos x / S`, `s² = sin² x / S`.

* `YhD`, `YhhD`, `YhxD`: `∂_h Y`, `∂_h² Y`, `∂_x ∂_h Y`. `YhD_eq`, `YhhD_eq` are the printed formulas
  `-d f / h` with `f = s c - (2/3) β c²`, and `(d/h²)(2/3)c²(s c + β (1 - (4/3) c²))`.
* `curve_Y`, `curve_YhD`, `curve_Y1`: derivatives along a curve `x = r(h)`.
* `YhhD_le`: `∂_h² Y ≤ 1.26 / (3h²)`.
* `YhxD_lt`: `∂_x ∂_h Y ≤ d s² / S < 1.28`. -/

@[expose] public section

open Real
namespace KeplerHand.Ch7B

/-- `∂_h Y` -/
noncomputable def YhD (h x : ℝ) : ℝ :=
  (2 * circS h x) ^ (1 / 3 : ℝ) / circS h x * (2 / 3 * h * cos x ^ 2 * circB h x - sin x * cos x)
/-- `∂_h² Y` -/
noncomputable def YhhD (h x : ℝ) : ℝ :=
  (2 * circS h x) ^ (1 / 3 : ℝ) / circS h x ^ 2 *
    (-(4 / 3) * h * cos x ^ 2 * (2 / 3 * h * cos x ^ 2 * circB h x - sin x * cos x)
      + circS h x * (2 / 3 * cos x ^ 2 * circB h x) - 2 / 3 * h * cos x ^ 3 * sin x)
/-- `∂_x ∂_h Y` -/
noncomputable def YhxD (h x : ℝ) : ℝ :=
  (2 * circS h x) ^ (1 / 3 : ℝ) / circS h x ^ 2 *
    (-(4 / 3) * (1 - h ^ 2) * (sin x * cos x)
        * (2 / 3 * h * cos x ^ 2 * circB h x - sin x * cos x)
      + circS h x * (-(4 / 3) * h * (sin x * cos x) * circB h x - (cos x ^ 2 - sin x ^ 2))
      + 2 / 3 * h ^ 2 * cos x ^ 2)

section curve
variable {h r' : ℝ} {r : ℝ → ℝ} (h0 : 0 < h) (h1 : h < 1) (c : 0 < cos (r h))
  (hr : HasDerivAt r r' h)
include h0 h1 hr

omit h0 h1 in
theorem S_curve : HasDerivAt (fun h => circS h (r h))
    (2 * h * cos (r h) ^ 2 + (1 - h ^ 2) * (2 * sin (r h) * cos (r h)) * r') h := by
  have a := (hasDerivAt_id h).pow 2
  have := a.add ((a.const_sub 1).mul (hr.sin.pow 2))
  refine this.congr_deriv ?_
  simp only [id, Pi.pow_apply]
  push_cast
  linear_combination (-2 * h) * sin_sq_add_cos_sq (r h)

theorem D_curve : HasDerivAt (fun h => (2 * circS h (r h)) ^ (1 / 3 : ℝ) / circS h (r h))
    (-(2 / 3) * ((2 * circS h (r h)) ^ (1 / 3 : ℝ) / circS h (r h) ^ 2) *
      (2 * h * cos (r h) ^ 2 + (1 - h ^ 2) * (2 * sin (r h) * cos (r h)) * r')) h := by
  have S := circS_pos h0 h1 (r h)
  have s := S_curve hr
  have := ((s.const_mul 2).rpow_const (p := 1 / 3) (Or.inl (by positivity))).div s S.ne'
  refine this.congr_deriv ?_
  rw [rpow_sub_one (by positivity)]
  field_simp; ring

include c in
theorem B_curve : HasDerivAt (fun h => circB h (r h))
    ((h * r' - sin (r h) * cos (r h)) / circS h (r h)) h := by
  have S := circS_pos h0 h1 (r h)
  have := ((((hasDerivAt_tan c.ne').comp h hr).div (hasDerivAt_id h) h0.ne').arctan)
  refine this.congr_deriv ?_
  have e : circS h (r h) = h ^ 2 * cos (r h) ^ 2 + sin (r h) ^ 2 := by
    unfold circS; linear_combination (-h ^ 2) * sin_sq_add_cos_sq (r h)
  have p : 0 < h ^ 2 * cos (r h) ^ 2 + sin (r h) ^ 2 := by positivity
  simp only [Function.comp, id, Pi.div_apply]
  rw [e, tan_eq_sin_div_cos]
  field_simp

include c in
theorem curve_Y : HasDerivAt (fun h => Yh h (r h)) (YhD h (r h) + Y1 (1 / 3) h (r h) * r') h := by
  have S := circS_pos h0 h1 (r h)
  have e : (fun h => Yh h (r h)) =ᶠ[nhds h] fun h =>
      (2 * circS h (r h)) ^ (1 / 3 : ℝ) / circS h (r h) * (circS h (r h) * circB h (r h)) := by
    filter_upwards [(S_curve hr).continuousAt.eventually_ne S.ne'] with x hx
    unfold Yh; field_simp
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  refine ((D_curve h0 h1 hr).mul ((S_curve hr).mul (B_curve h0 h1 c hr))).congr_deriv ?_
  unfold YhD Y1
  simp only [Pi.mul_apply]
  rw [sin_two_mul]
  field_simp; ring

include c in
theorem curve_YhD : HasDerivAt (fun h => YhD h (r h)) (YhhD h (r h) + YhxD h (r h) * r') h := by
  have S := circS_pos h0 h1 (r h)
  have n := ((((hasDerivAt_id h).const_mul (2 / 3)).mul (hr.cos.pow 2)).mul
    (B_curve h0 h1 c hr)).sub (hr.sin.mul hr.cos)
  refine ((D_curve h0 h1 hr).mul n).congr_deriv ?_
  unfold YhhD YhxD
  simp only [id, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
  push_cast
  field_simp; ring

include c in
theorem curve_Y1 : HasDerivAt (fun h => Y1 (1 / 3) h (r h))
    (YhxD h (r h) - curvJ (1 / 3) h (r h) * r') h := by
  have S := circS_pos h0 h1 (r h)
  have hs2 : HasDerivAt (fun h => sin (2 * r h)) (cos (2 * r h) * (2 * r')) h :=
    (hr.const_mul 2).sin
  have n := ((((((hasDerivAt_id h).pow 2).const_sub 1).mul hs2).const_mul (1 / 3)).mul
    (B_curve h0 h1 c hr)).add (hasDerivAt_id h)
  refine ((D_curve h0 h1 hr).mul n).congr_deriv ?_
  unfold YhxD curvJ
  simp only [id, Pi.pow_apply, Pi.mul_apply, Pi.add_apply]
  rw [sin_two_mul, cos_two_mul]
  have e : circS h (r h) = h ^ 2 + (1 - h ^ 2) * sin (r h) ^ 2 := rfl
  have e2 := sin_sq_add_cos_sq (r h)
  generalize (2 * circS h (r h)) ^ (1 / 3 : ℝ) = D
  generalize circB h (r h) = β
  generalize circS h (r h) = T at *
  generalize sin (r h) = s at *
  generalize cos (r h) = k at *
  have key : -(2 / 3) * (2 * h * k ^ 2 + (1 - h ^ 2) * (2 * s * k) * r')
        * (1 / 3 * ((1 - h ^ 2) * (2 * s * k)) * β + h)
      + T * (1 / 3 * (-(2 * h) * (2 * s * k) + (1 - h ^ 2) * ((2 * k ^ 2 - 1) * (2 * r'))) * β + 1)
      + 1 / 3 * ((1 - h ^ 2) * (2 * s * k)) * (h * r' - s * k) =
      (-(4 / 3) * (1 - h ^ 2) * (s * k) * (2 / 3 * h * k ^ 2 * β - s * k)
        + T * (-(4 / 3) * h * (s * k) * β - (k ^ 2 - s ^ 2)) + 2 / 3 * h ^ 2 * k ^ 2)
      - ((1 - 2 * (1 / 3)) * h * ((1 - h ^ 2) * (2 * s * k))
        - 1 / 3 * (T * (2 * (1 - h ^ 2) * (2 * k ^ 2 - 1))
          - (1 - 1 / 3) * ((1 - h ^ 2) * (2 * s * k)) ^ 2) * β) * r' := by
    linear_combination (-T) * e2 + 2 * k ^ 2 * e
  have := congrArg (D / T ^ 2 * ·) key
  beta_reduce at this
  refine Eq.trans ?_ (this.trans ?_)
  · push_cast; field_simp; ring
  · ring

end curve

section bounds
variable {h x : ℝ} (h0 : 0 < h) (h1 : h < 1)
include h0 h1

omit h1 in
theorem cos_sq_B (c : 0 < cos x) : cos (circB h x) ^ 2 = h ^ 2 * cos x ^ 2 / circS h x := by
  have p : 0 < h ^ 2 * cos x ^ 2 + sin x ^ 2 := by positivity
  unfold circB
  rw [cos_sq_arctan, circS_eq, tan_eq_sin_div_cos]; field_simp

omit h1 in
theorem sin_cos_B (c : 0 < cos x) :
    sin (circB h x) * cos (circB h x) = h * (sin x * cos x) / circS h x := by
  have p : 0 < h ^ 2 * cos x ^ 2 + sin x ^ 2 := by positivity
  have k : sin (circB h x) = tan x / h * cos (circB h x) := by
    have := cos_arctan_pos (tan x / h)
    have t := tan_arctan (tan x / h)
    rw [tan_eq_sin_div_cos] at t
    unfold circB
    rw [← (div_eq_iff this.ne').1 t]
  rw [k, mul_assoc, ← sq, cos_sq_B h0 c, circS_eq, tan_eq_sin_div_cos]; field_simp

/-- the printed `∂_h Y = -d f / h` -/
theorem YhD_eq (c : 0 < cos x) : YhD h x = -(2 * circS h x) ^ (1 / 3 : ℝ) *
    (sin (circB h x) * cos (circB h x) - 2 / 3 * circB h x * cos (circB h x) ^ 2) / h := by
  have S := circS_pos h0 h1 x
  rw [sin_cos_B h0 c, cos_sq_B h0 c]; unfold YhD; field_simp; ring

/-- the printed `∂_h² Y` -/
theorem YhhD_eq (c : 0 < cos x) : YhhD h x = (2 * circS h x) ^ (1 / 3 : ℝ) / h ^ 2 *
    (2 / 3 * cos (circB h x) ^ 2 * (sin (circB h x) * cos (circB h x)
      + circB h x * (1 - 4 / 3 * cos (circB h x) ^ 2))) := by
  have S := circS_pos h0 h1 x
  rw [sin_cos_B h0 c, cos_sq_B h0 c]; unfold YhhD; field_simp; ring

theorem d_le : (2 * circS h x) ^ (1 / 3 : ℝ) ≤ 1.26 := by
  have S := circS_pos h0 h1 x
  have := circS_le_one h0 h1 x
  calc (2 * circS h x) ^ (1 / 3 : ℝ) ≤ (1.26 ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
        rpow_le_rpow (by positivity) (by norm_num; linarith) (by norm_num)
    _ = 1.26 := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num

/-- `0 ≤ (2/3) c² (s c + β (1 - (4/3) c²)) ≤ 1/3` for positive `β` -/
theorem bracket {β : ℝ} (b0 : 0 ≤ β) (b1 : β < π / 2) :
    0 ≤ 2 / 3 * cos β ^ 2 * (sin β * cos β + β * (1 - 4 / 3 * cos β ^ 2)) ∧
    2 / 3 * cos β ^ 2 * (sin β * cos β + β * (1 - 4 / 3 * cos β ^ 2)) ≤ 1 / 3 := by
  have c : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], b1⟩
  have s : 0 ≤ sin β := sin_nonneg_of_nonneg_of_le_pi b0 (by linarith [pi_pos])
  have t : β * cos β ≤ sin β := by
    have := le_tan b0 b1
    rwa [tan_eq_sin_div_cos, le_div_iff₀ c] at this
  have e := sin_sq_add_cos_sq β
  have h2 : 2 * (sin β * cos β) ≤ 1 := by nlinarith [sq_nonneg (sin β - cos β)]
  have sc : 0 ≤ sin β * cos β := mul_nonneg s c.le
  have c1 : cos β ^ 2 ≤ 1 := cos_sq_le_one β
  rcases le_total 0 (1 - 4 / 3 * cos β ^ 2) with H | H
  · refine ⟨by positivity, ?_⟩
    have k := mul_le_mul_of_nonneg_right t (mul_nonneg c.le H)
    have k2 : 0 ≤ sin β * cos β * cos β ^ 2 := by positivity
    nlinarith
  · have k := mul_le_mul_of_nonpos_right t H
    have k1 : 0 ≤ cos β * (sin β * cos β + β * (1 - 4 / 3 * cos β ^ 2)) := by
      have : 0 ≤ sin β * (1 - cos β ^ 2 / 3) := mul_nonneg s (by linarith)
      nlinarith
    constructor
    · nlinarith [mul_nonneg c.le k1]
    · have k2 : β * (1 - 4 / 3 * cos β ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos b0 H
      have k3 : cos β ^ 2 * (β * (1 - 4 / 3 * cos β ^ 2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) k2
      have k4 : cos β ^ 2 * (sin β * cos β) ≤ sin β * cos β := mul_le_of_le_one_left sc c1
      nlinarith

/-- `∂_h² Y ≤ 1.26 / (3 h²)`; odd symmetry covers the negative angles -/
theorem YhhD_le (hx : |x| < π / 2) : YhhD h x ≤ 1.26 / (3 * h ^ 2) := by
  have c := cos_pos_of_abs hx
  have S := circS_pos h0 h1 x
  have d := d_le h0 h1 (x := x)
  have d0 : 0 ≤ (2 * circS h x) ^ (1 / 3 : ℝ) := by positivity
  have hp : 0 < h ^ 2 := by positivity
  rw [YhhD_eq h0 h1 c]
  have b1 : circB h x < π / 2 := arctan_lt_pi_div_two _
  have b2 : -(π / 2) < circB h x := neg_pi_div_two_lt_arctan _
  have goal : ∀ y : ℝ, y ≤ 1 / 3 →
      (2 * circS h x) ^ (1 / 3 : ℝ) / h ^ 2 * y ≤ 1.26 / (3 * h ^ 2) := by
    intro y hy
    calc _ ≤ (2 * circS h x) ^ (1 / 3 : ℝ) / h ^ 2 * (1 / 3) :=
          mul_le_mul_of_nonneg_left hy (by positivity)
      _ ≤ 1.26 / h ^ 2 * (1 / 3) := by gcongr
      _ = _ := by field_simp
  apply goal
  rcases le_total 0 (circB h x) with b | b
  · exact (bracket h0 h1 b b1).2
  · have := (bracket h0 h1 (neg_nonneg.2 b) (by linarith)).1
    rw [cos_neg, sin_neg] at this
    nlinarith

/-- maximum of `z (1 - p z)^{2/3}` on `[0,1]`, cubed: at `z = 1` or at `z = 3 / (5p)` -/
theorem z_max {z : ℝ} (hh : 0.63 ≤ h) (z0 : 0 ≤ z) (z1 : z ≤ 1) :
    z ^ 3 * (1 - (1 - h ^ 2) * z) ^ 2 < 1.048 * h ^ 4 := by
  obtain ⟨p, hp⟩ : ∃ p, p = 1 - h ^ 2 := ⟨_, rfl⟩
  have e : h ^ 4 = (1 - p) ^ 2 := by rw [hp]; ring
  have p0 : 0 < p := by rw [hp]; nlinarith
  have p1 : p ≤ 0.6031 := by rw [hp]; nlinarith
  rw [← hp, e]
  rcases le_total p 0.6 with H | H
  · have m : MonotoneOn (fun z : ℝ => z ^ 3 * (1 - p * z) ^ 2) (Set.Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (Continuous.continuousOn (by fun_prop)) (Differentiable.differentiableOn (by fun_prop))
      intro w hw
      have hw := interior_subset hw
      have d : HasDerivAt (fun z : ℝ => z ^ 3 * (1 - p * z) ^ 2)
          (w ^ 2 * (1 - p * w) * (3 - 5 * p * w)) w := by
        refine (((hasDerivAt_id w).pow 3).mul
          ((((hasDerivAt_id w).const_mul p).const_sub 1).pow 2)).congr_deriv ?_
        simp only [id, Pi.pow_apply]; push_cast; ring
      rw [d.deriv]
      have := mul_le_mul H hw.2 hw.1 (by norm_num)
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)
    have := m ⟨z0, z1⟩ ⟨zero_le_one, le_rfl⟩ z1
    simp only [mul_one, one_pow, one_mul] at this
    have : 0 < (1 - p) ^ 2 := by apply pow_pos; linarith
    linarith
  · obtain ⟨w, hw⟩ : ∃ w, w = p * z := ⟨_, rfl⟩
    have w0 : 0 ≤ w := by rw [hw]; positivity
    have w1 : w ≤ 1 := by rw [hw]; nlinarith
    have k : w ^ 3 * (1 - w) ^ 2 ≤ 0.03456 := by
      have : 0 ≤ (w - 3 / 5) ^ 2 * (w ^ 2 * (1 - w) + 0.32 * w * (1 - w) + 0.12 * w ^ 2 + 0.096) := by
        have := sub_nonneg.2 w1
        positivity
      nlinarith
    have p3 : 0.216 ≤ p ^ 3 := by
      calc (0.216 : ℝ) = 0.6 ^ 3 := by norm_num
        _ ≤ p ^ 3 := by gcongr
    have q0 : 0 ≤ z ^ 3 * (1 - p * z) ^ 2 := by positivity
    have q : p ^ 3 * (z ^ 3 * (1 - p * z) ^ 2) ≤ 0.03456 := by rw [hw] at k; linarith
    have := mul_le_mul_of_nonneg_right p3 q0
    have r : 0.1575 ≤ (1 - p) ^ 2 := by nlinarith
    nlinarith

omit h1 in
/-- `f` has the sign of `β` -/
theorem sinB (c : 0 < cos x) : 0 ≤ sin x * circB h x ∧ h * cos x * (sin x * circB h x) ≤ sin x ^ 2 := by
  obtain ⟨u, hu⟩ : ∃ u, u = tan x / h := ⟨_, rfl⟩
  have e : sin x = h * cos x * u := by rw [hu, tan_eq_sin_div_cos]; field_simp
  have k : 0 ≤ u * arctan u ∧ u * arctan u ≤ u ^ 2 := by
    rcases le_total 0 u with U | U
    · have := arctan_nonneg.2 U
      have := arctan_le_self U
      constructor <;> nlinarith
    · have a := arctan_nonneg.2 (neg_nonneg.2 U)
      have b := arctan_le_self (neg_nonneg.2 U)
      rw [arctan_neg] at a b
      constructor <;> nlinarith
  unfold circB
  rw [← hu, e]
  have hc : 0 < h * cos x := by positivity
  constructor
  · rw [mul_assoc]; exact mul_nonneg hc.le k.1
  · have := mul_le_mul_of_nonneg_left k.2 (sq_nonneg (h * cos x))
    linarith

/-- `∂_x ∂_h Y ≤ d s² / S` -/
theorem YhxD_le (c : 0 < cos x) :
    YhxD h x ≤ (2 * circS h x) ^ (1 / 3 : ℝ) / circS h x ^ 2 * sin x ^ 2 := by
  have S := circS_pos h0 h1 x
  obtain ⟨b0, b1⟩ := sinB h0 c
  have p : 0 < 1 - h ^ 2 := by nlinarith
  have hc : 0 < h * cos x := by positivity
  unfold YhxD
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have e : circS h x = h ^ 2 + (1 - h ^ 2) * sin x ^ 2 := rfl
  have e2 := sin_sq_add_cos_sq x
  -- `-(∂_x d) f / h - d f_β / S`, times `S² / d`
  have id : -(4 / 3) * (1 - h ^ 2) * (sin x * cos x)
        * (2 / 3 * h * cos x ^ 2 * circB h x - sin x * cos x)
      + circS h x * (-(4 / 3) * h * (sin x * cos x) * circB h x - (cos x ^ 2 - sin x ^ 2))
      + 2 / 3 * h ^ 2 * cos x ^ 2 =
      -(2 / 3) * (1 - h ^ 2) * cos x ^ 2 *
          (sin x ^ 2 - 2 / 3 * (h * cos x * (sin x * circB h x)))
        - (h ^ 2 * cos x ^ 2 / 3 - sin x ^ 2 + 4 / 3 * (h * cos x * (sin x * circB h x))) := by
    rw [e]
    linear_combination (1 - h ^ 2) *
      (sin x ^ 2 - 4 / 3 * h * sin x * cos x * circB h x) * e2
  rw [id]
  have k1 := mul_nonneg hc.le b0
  have k2 : 0 ≤ (1 - h ^ 2) * cos x ^ 2 *
      (sin x ^ 2 - 2 / 3 * (h * cos x * (sin x * circB h x))) :=
    mul_nonneg (by positivity) (by linarith)
  have k3 : 0 ≤ h ^ 2 * cos x ^ 2 := by positivity
  linarith

/-- `∂_x ∂_h Y < 1.28` -/
theorem YhxD_lt (hh : 0.63 ≤ h) (c : 0 < cos x) : YhxD h x < 1.28 := by
  have S := circS_pos h0 h1 x
  refine (YhxD_le h0 h1 c).trans_lt ?_
  have z1 : sin x ^ 2 / circS h x ≤ 1 := by
    rw [div_le_one S, circS_eq]; nlinarith [sq_nonneg (h * cos x)]
  have k := z_max h0 h1 hh (z := sin x ^ 2 / circS h x) (by positivity) z1
  have e : 1 - (1 - h ^ 2) * (sin x ^ 2 / circS h x) = h ^ 2 / circS h x := by
    field_simp; unfold circS; ring
  rw [e] at k
  have d3 : ((2 * circS h x) ^ (1 / 3 : ℝ)) ^ 3 = 2 * circS h x := by
    rw [← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
  apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
  have e3 : ((2 * circS h x) ^ (1 / 3 : ℝ) / circS h x ^ 2 * sin x ^ 2) ^ 3 * h ^ 4 =
      2 * ((sin x ^ 2 / circS h x) ^ 3 * (h ^ 2 / circS h x) ^ 2) := by
    rw [mul_pow, div_pow, d3]; field_simp
  have h4 : 0 < h ^ 4 := by positivity
  apply lt_of_mul_lt_mul_right _ h4.le
  rw [e3]; nlinarith

end bounds
end KeplerHand.Ch7B
