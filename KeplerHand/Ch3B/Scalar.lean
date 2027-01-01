module

public import KeplerHand.Contracts.SupportedDefs
public import KeplerHand.Contracts.Trig

/-! Chapter 3, free side: one-variable estimates in the signed angle `s` and `ρ = r sin s`. -/

@[expose] public section

open Real
namespace KeplerHand.Supported

theorem le_of_deriv_nonneg {f f' : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (h : ∀ x ∈ Set.Icc p q, HasDerivAt f (f' x) x) (h0 : ∀ x ∈ Set.Icc p q, 0 ≤ f' x) :
    f p ≤ f q := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc p q)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => ?_) (fun x hx => ?_) (Set.left_mem_Icc.2 hpq) (Set.right_mem_Icc.2 hpq) hpq
  · rw [interior_Icc] at hx
    exact (h x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hx
    rw [(h x (Set.Ioo_subset_Icc_self hx)).deriv]; exact h0 x (Set.Ioo_subset_Icc_self hx)

/-! ### Taylor bounds -/
theorem sin_ge5 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ sin x := sin_ge_sub_cube hx
theorem cos_ge6 {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  have := le_of_deriv_nonneg (f := fun x => cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
    (f' := fun x => -sin x - (-x + x ^ 3 / 6 - x ^ 5 / 120)) hx
    (fun x _ => by
      have h1 := (hasDerivAt_id x)
      have := (hasDerivAt_cos x).sub (((((hasDerivAt_const x (1:ℝ)).sub ((h1.pow 2).div_const 2)).add
        ((h1.pow 4).div_const 24)).sub ((h1.pow 6).div_const 720)))
      refine this.congr_deriv ?_
      simp only [id]; ring)
    (fun x hx => by have := sin_le_sub_cube_add_pow_five hx.1; norm_num at this ⊢; linarith)
  simp at this; linarith
theorem sin_ge7 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  have := le_of_deriv_nonneg (f := fun x => sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040))
    (f' := fun x => cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)) hx
    (fun x _ => by
      have h1 := (hasDerivAt_id x)
      have := (hasDerivAt_sin x).sub ((((h1).sub ((h1.pow 3).div_const 6)).add
        ((h1.pow 5).div_const 120)).sub ((h1.pow 7).div_const 5040))
      refine this.congr_deriv ?_
      simp only [id]; ring)
    (fun x hx => by have := cos_ge6 hx.1; linarith)
  simp at this; linarith

/-- `tan(s/2)/s ≤ 1/2 + .045 s²`, cleared of denominators. -/
theorem one_sub_cos_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 0.81) :
    1 - cos s ≤ s * sin s * (1 / 2 + 0.045 * s ^ 2) := by
  have hc := cos_ge6 h0
  have hs := sin_ge7 h0
  have hs2 : s ^ 2 ≤ 0.6561 := by nlinarith
  have h : s * (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040) * (1 / 2 + 0.045 * s ^ 2)
      ≤ s * sin s * (1 / 2 + 0.045 * s ^ 2) := by gcongr
  refine le_trans ?_ h
  have key : 0 ≤ s ^ 4 * (0.0033333 - 0.00472 * s ^ 2 + 0.000275 * s ^ 4 - 0.00001 * s ^ 6) := by
    apply mul_nonneg (by positivity)
    nlinarith [sq_nonneg s, sq_nonneg (s^2), mul_nonneg (sq_nonneg s) (sq_nonneg (s^2))]
  nlinarith [sq_nonneg (s^2), sq_nonneg (s^3), sq_nonneg (s^4), sq_nonneg (s^5)]

/-! ### The function `A` -/
noncomputable def Ig (r u : ℝ) : ℝ := r * sin u / √(1 + (r * sin u) ^ 2)
noncomputable def Ar (r s : ℝ) : ℝ := ∫ u in (0:ℝ)..s, Ig r u

theorem Ig_cont (r : ℝ) : Continuous (Ig r) := by
  have h : Continuous fun u => r * sin u := continuous_const.mul continuous_sin
  exact h.div (continuous_sqrt.comp (continuous_const.add (h.pow 2))) (fun x => by positivity)
theorem Ar_deriv (r s : ℝ) : HasDerivAt (Ar r) (Ig r s) s :=
  intervalIntegral.integral_hasDerivAt_right ((Ig_cont r).intervalIntegrable _ _)
    ((Ig_cont r).stronglyMeasurableAtFilter _ _) (Ig_cont r).continuousAt
@[simp] theorem Ar_zero (r : ℝ) : Ar r 0 = 0 := by simp [Ar]

theorem sin_nn {s x : ℝ} (h1 : s ≤ 0.81) (hx : x ∈ Set.Icc 0 s) : 0 ≤ sin x :=
  sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [pi_gt_three, hx.2])

theorem Ar_nonneg {r s : ℝ} (hr : 0 ≤ r) (h0 : 0 ≤ s) (h1 : s ≤ 0.81) : 0 ≤ Ar r s := by
  have := le_of_deriv_nonneg (f := Ar r) h0 (fun x _ => Ar_deriv r x)
    (fun x hx => by have := sin_nn h1 hx; unfold Ig; positivity)
  simpa using this

/-- `A ≤ r(1 - cos s) - s ρ³/9`. -/
theorem Ar_le {r s : ℝ} (hr : 0 ≤ r) (hr2 : r ^ 2 ≤ 1 / 8) (h0 : 0 ≤ s) (h1 : s ≤ 0.73) :
    Ar r s ≤ r * (1 - cos s) - s * (r * sin s) ^ 3 / 9 := by
  have := le_of_deriv_nonneg (f := fun x => r * (1 - cos x) - x * (r * sin x) ^ 3 / 9 - Ar r x)
    (f' := fun x => r * sin x - ((r * sin x) ^ 3 + x * (3 * (r * sin x) ^ 2 * (r * cos x))) / 9
      - Ig r x) h0
    (fun x _ => by
      have h1 := (hasDerivAt_id x)
      have := (((((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_cos x)).const_mul r).sub
        ((h1.mul (((hasDerivAt_sin x).const_mul r).pow 3)).div_const 9))).sub (Ar_deriv r x)
      refine this.congr_deriv ?_
      simp only [id, Pi.pow_apply]; ring)
    (fun x hx => by
      have hs := sin_nn (by linarith) hx
      have hx0 := hx.1
      have hx1 : x ≤ 0.73 := hx.2.trans h1
      -- ρ² ≤ .0624
      have hsx : sin x ≤ x := sin_le hx0
      set ρ := r * sin x with hρ
      have hρ0 : 0 ≤ ρ := by positivity
      have hρ2 : ρ ^ 2 ≤ 0.0667 := by
        have : sin x ^ 2 ≤ 0.533 := by nlinarith
        rw [hρ, mul_pow]; nlinarith [sq_nonneg (sin x), sq_nonneg r]
      have hI : Ig r x ≤ ρ * (1 - 4 * ρ ^ 2 / 9) := by
        unfold Ig; rw [← hρ, div_le_iff₀ (by positivity)]
        have hq : 1 ≤ (1 - 4 * ρ ^ 2 / 9) * √(1 + ρ ^ 2) := by
          have h2 : 0 ≤ 1 - 4 * ρ ^ 2 / 9 := by linarith
          rw [← abs_of_nonneg (mul_nonneg h2 (sqrt_nonneg (1 + ρ^2))), ← sqrt_sq_eq_abs]
          apply one_le_sqrt.2
          rw [mul_pow, sq_sqrt (by positivity)]
          have : 0 ≤ ρ ^ 2 := by positivity
          generalize ρ ^ 2 = z at *
          nlinarith [mul_nonneg this (by linarith : 0 ≤ 0.0667 - z), mul_nonneg this this,
            mul_nonneg this (mul_nonneg this this)]
        nlinarith
      -- sin x - x cos x ≥ 0
      have hxc : x * cos x ≤ sin x := by
        have hc := cos_le_one_sub_sq_div_two_add_pow_four x
        have hs' := sin_ge_sub_cube hx0
        have : x * cos x ≤ x * (1 - x ^ 2 / 2 + x ^ 4 / 24) := by gcongr
        have h3 : 0 ≤ x ^ 3 * (8 - x ^ 2) := mul_nonneg (by positivity) (by nlinarith)
        nlinarith
      have h4 : ρ ^ 2 * r * (x * cos x) ≤ ρ ^ 2 * r * sin x := by gcongr
      have h5 : ρ ^ 2 * r * sin x = ρ ^ 3 := by rw [hρ]; ring
      nlinarith)
  simp at this; linarith

/-- `A ≥ r(1 - cos s)/√(1+z²)` with `z = r sin s`. -/
theorem le_Ar_sqrt {r s : ℝ} (hr : 0 ≤ r) (h0 : 0 ≤ s) (h1 : s ≤ 0.81) :
    r * (1 - cos s) ≤ √(1 + (r * sin s) ^ 2) * Ar r s := by
  have := le_of_deriv_nonneg (f := fun x => √(1 + (r * sin s) ^ 2) * Ar r x - r * (1 - cos x))
    (f' := fun x => √(1 + (r * sin s) ^ 2) * Ig r x - r * sin x) h0
    (fun x _ => by
      have := ((Ar_deriv r x).const_mul (√(1 + (r * sin s) ^ 2))).sub
        (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_cos x)).const_mul r)
      refine this.congr_deriv ?_
      ring)
    (fun x hx => by
      have hs := sin_nn h1 hx
      have hm : sin x ≤ sin s := sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [hx.1, pi_gt_three]) (by linarith [pi_gt_three]) hx.2
      have hq : √(1 + (r * sin x) ^ 2) ≤ √(1 + (r * sin s) ^ 2) := by gcongr
      have hp : 0 < √(1 + (r * sin x) ^ 2) := sqrt_pos.2 (by positivity)
      have : r * sin x ≤ √(1 + (r * sin s) ^ 2) * Ig r x := by
        unfold Ig
        rw [mul_div_assoc', le_div_iff₀ hp]
        have : 0 ≤ r * sin x := by positivity
        rw [mul_comm]; gcongr
      linarith)
  simp at this; linarith

/-- `tan(s/2)/s ≥ 1/2 + s²/24`, cleared of denominators. -/
theorem le_one_sub_cos {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 0.81) :
    s * sin s * (1 / 2 + s ^ 2 / 24) ≤ 1 - cos s := by
  have c := cos_le_one_sub_sq_div_two_add_pow_four s
  have hs := sin_le_sub_cube_add_pow_five h0

  have h : s * sin s * (1 / 2 + s ^ 2 / 24) ≤
      s * (s - s ^ 3 / 6 + s ^ 5 / 120) * (1 / 2 + s ^ 2 / 24) := by gcongr
  have : 0 ≤ s ^ 6 * (1 - s ^ 2) := mul_nonneg (by positivity) (by nlinarith)
  have : 0 ≤ s ^ 6 := by positivity
  linarith

/-- `A ≥ r(1 - cos s)/√(1+z²) ≥ s z/2`. -/
theorem le_Ar {r s : ℝ} (hr : 0 ≤ r) (hr2 : r ^ 2 ≤ 1 / 8) (h0 : 0 ≤ s) (h1 : s ≤ 0.73) :
    s * (r * sin s) / 2 ≤ Ar r s := by
  have hs : 0 ≤ sin s := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_gt_three])
  have a := le_Ar_sqrt hr h0 (by linarith : s ≤ 0.81)
  have b := mul_le_mul_of_nonneg_left (le_one_sub_cos h0 (by linarith)) hr
  have z2 : (r * sin s) ^ 2 ≤ s ^ 2 / 8 := by
    have : sin s ^ 2 ≤ s ^ 2 := by gcongr; exact sin_le h0
    rw [mul_pow]; nlinarith [sq_nonneg (sin s), sq_nonneg r]
  have q : √(1 + (r * sin s) ^ 2) ≤ 1 + s ^ 2 / 12 := by
    rw [sqrt_le_left (by positivity)]; nlinarith [sq_nonneg (s ^ 2), sq_nonneg s]
  have hp : 0 < √(1 + (r * sin s) ^ 2) := sqrt_pos.2 (by positivity)
  have hz : 0 ≤ s * (r * sin s) / 2 := by positivity
  have k := mul_le_mul_of_nonneg_left q hz
  rw [← mul_le_mul_iff_right₀ hp]
  linarith

/-- `A ≥ .97 r(1 - cos s)` when `z ≤ .13`. -/
theorem le_Ar97 {r s : ℝ} (hr : 0 ≤ r) (h0 : 0 ≤ s) (h1 : s ≤ 0.81) (hz : 0 ≤ r * sin s)
    (hz1 : r * sin s ≤ 0.13) : 0.97 * (r * (1 - cos s)) ≤ Ar r s := by
  have a := le_Ar_sqrt hr h0 h1
  have q : √(1 + (r * sin s) ^ 2) ≤ 1.03 := by
    rw [sqrt_le_left (by norm_num)]; nlinarith
  have hA := Ar_nonneg hr h0 h1
  have := mul_le_mul_of_nonneg_right q hA
  linarith

/-! ### The fourth root of `w² = 1 + 2ρ² + 2ρ√(1+ρ²)` -/
theorem sqrt_one_add_sq_ge {z : ℝ} (h1 : z ^ 2 ≤ 1) : 1 + z ^ 2 / 2 - z ^ 4 / 8 ≤ √(1 + z ^ 2) := by
  apply le_sqrt_of_sq_le
  have : 0 ≤ z ^ 2 := by positivity
  have e : z ^ 4 = (z ^ 2) ^ 2 := by ring
  rw [e]; generalize z ^ 2 = x at *
  nlinarith [pow_nonneg this 3, mul_nonneg (pow_nonneg this 3) (sub_nonneg.2 h1)]
theorem sqrt_one_add_sq_le (z : ℝ) : √(1 + z ^ 2) ≤ 1 + z ^ 2 / 2 := by
  rw [sqrt_le_left (by positivity)]; nlinarith [sq_nonneg (z^2)]

/-- fourth root below `W` (`z = -ρ`) -/
theorem root4_lo {z q : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 0.13) (hq : 0 ≤ q)
    (h : q ^ 4 = 1 + 2 * z ^ 2 - 2 * z * √(1 + z ^ 2)) :
    1 - z / 2 ≤ q := by
  have hs2 := sqrt_one_add_sq_le z
  apply le_of_not_gt; intro hlt
  · have h3 : q ^ 4 < (1 - z / 2) ^ 4 := by gcongr
    have h4 : 2 * z * √(1 + z ^ 2) ≤ 2 * z * (1 + z ^ 2 / 2) := by gcongr
    nlinarith [pow_nonneg h0 2, pow_nonneg h0 3, mul_nonneg (pow_nonneg h0 2) (sub_nonneg.2 h1),
      mul_nonneg (pow_nonneg h0 3) (sub_nonneg.2 h1)]

end KeplerHand.Supported
