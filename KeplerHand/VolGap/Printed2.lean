module

public import KeplerHand.VolGap.Printed

/-! Section 23.2, the remaining displayed formulas and printed numbers, each as printed.
Lengths are half-lengths, `ℓ = 1.2315`, `u = 1.3254`, `q = 2 - x²`, `r_x = 2/√(4-x²)`. -/

@[expose] public section

namespace KeplerHand.Vol
open Real

/-! ### Type 2 -/

theorem cube_concave (a b : ℝ) : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => x * (2 - x ^ 2) / 3 + (a * x + b)) := by
  have h := ((convexOn_pow 3).smul (by norm_num : (0:ℝ) ≤ 1 / 3)).neg
  have h2 : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => (a + 2 / 3) * x + b) :=
    ⟨convex_Ici 0, fun x _ y _ s t _ _ hst => le_of_eq (by
      simp only [smul_eq_mul]; linear_combination b * hst)⟩
  refine (h.add h2).congr fun x _ => ?_
  simp only [Pi.add_apply, Pi.neg_apply, smul_eq_mul]; ring

/-- "This is concave on each side of `1.26`". -/
theorem scoreTwo_concave : ConcaveOn ℝ (Set.Icc 0 1.26) scoreTwo ∧
    ConcaveOn ℝ (Set.Ici 1.26) scoreTwo := by
  constructor
  · refine ((cube_concave (k₁ / √2 - k₂ / 0.26) (k₂ * (1.26 / 0.26) - k₁)).subset
      (fun x (hx : x ∈ Set.Icc (0:ℝ) 1.26) => hx.1) (convex_Icc _ _)).congr fun x hx => ?_
    unfold scoreTwo Lfun
    rw [max_eq_left (div_nonneg (by linarith [hx.2]) (by norm_num))]
    ring
  · refine ((cube_concave (k₁ / √2) (- k₁)).subset
      (fun x hx => le_trans (by norm_num : (0:ℝ) ≤ 1.26) hx) (convex_Ici _)).congr fun x hx => ?_
    unfold scoreTwo Lfun
    rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith [Set.mem_Ici.1 hx]) (by norm_num))]
    ring

/-- "positive at `1` and `1.26` and zero at `√2`. At `ℓ`, `1.26` and `u` it exceeds `0.011`." -/
theorem scoreTwo_values : 0 < scoreTwo 1 ∧ 0 < scoreTwo 1.26 ∧ scoreTwo √2 = 0 ∧
    0.011 < scoreTwo 1.2315 ∧ 0.011 < scoreTwo 1.26 ∧ 0.011 < scoreTwo 1.3254 := by
  have hw2 : √2 ^ 2 = 2 := by norm_num
  have hwl : 1.41421356 < √2 := by num_bound
  refine ⟨by num_bound, by num_bound, ?_, by num_bound, by num_bound, by num_bound⟩
  unfold scoreTwo Lfun
  rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)), hw2,
    div_self (by positivity)]
  ring

/-! ### Type 3: the formula for `ω` -/

theorem tan_half_arctan (t : ℝ) : tan (arctan t / 2) = t / (1 + √(1 + t ^ 2)) := by
  have hc : 0 < cos (arctan t / 2) := cos_pos_of_mem_Ioo
    ⟨by linarith [neg_pi_div_two_lt_arctan t, pi_pos], by linarith [arctan_lt_pi_div_two t, pi_pos]⟩
  have h1 : sin (arctan t) = 2 * sin (arctan t / 2) * cos (arctan t / 2) := by
    rw [← sin_two_mul]; congr 1; ring
  have h2 : cos (arctan t) = 2 * cos (arctan t / 2) ^ 2 - 1 := by
    rw [← cos_two_mul]; congr 1; ring
  have h : tan (arctan t / 2) = sin (arctan t) / (1 + cos (arctan t)) := by
    rw [h1, h2, tan_eq_sin_div_cos]; field_simp; ring
  rw [h, sin_arctan, cos_arctan]
  have : 0 < √(1 + t ^ 2) := sqrt_pos.2 (by positivity)
  field_simp
  ring

/-- "Its spherical triangle has perpendicular legs `arctan(y/x)` and `arctan(H/r)`. The tangent of half
its area is the product of the half-angle tangents." -/
theorem omega_legs {r x : ℝ} (hx : 0 < x) (hxr : x ≤ r) (hr : r ^ 2 < 2) :
    tan (gapOmega r x / 2) =
      tan (arctan (√(r ^ 2 - x ^ 2) / x) / 2) * tan (arctan (√(2 - r ^ 2) / r) / 2) ∧
    tan (gapOmega r x / 2) =
      √(r ^ 2 - x ^ 2) * √(2 - r ^ 2) / ((r + x) * (√2 + r)) := by
  have hr0 : 0 < r := hx.trans_le hxr
  have e2 : tan (gapOmega r x / 2) =
      √(r ^ 2 - x ^ 2) * √(2 - r ^ 2) / ((r + x) * (√2 + r)) := by
    unfold gapOmega
    rw [mul_div_cancel_left₀ _ (two_ne_zero), tan_arctan]
  refine ⟨?_, e2⟩
  rw [e2, tan_half_arctan, tan_half_arctan]
  have a1 : √(1 + (√(r ^ 2 - x ^ 2) / x) ^ 2) = r / x := by
    rw [div_pow, sq_sqrt (by nlinarith), show 1 + (r ^ 2 - x ^ 2) / x ^ 2 = (r / x) ^ 2 by
      field_simp; ring, sqrt_sq (by positivity)]
  have a2 : √(1 + (√(2 - r ^ 2) / r) ^ 2) = √2 / r := by
    rw [div_pow, sq_sqrt (by linarith), show 1 + (2 - r ^ 2) / r ^ 2 = (√2 / r) ^ 2 by
      rw [div_pow, sq_sqrt (by norm_num)]; field_simp; ring, sqrt_sq (by positivity)]
  rw [a1, a2]
  have : 0 < √2 := by positivity
  field_simp
  ring

/-! ### Fixed base circle -/

/-- The display for `(1/(xy)) d²p_x/dα²`, with `x = r sin α`, `y = r cos α`; `m` is `1_{x<1.26}`. -/
theorem second_display {m r H α : ℝ} (hr : 0 < r) (hH : 0 < H) (hs : 0 < sin α) (hc : 0 < cos α)
    (hq : (r * sin α) ^ 2 < 2) :
    let x := r * sin α
    let y := r * cos α
    let q := 2 - x ^ 2
    sideA'' m r H α / (x * y) = -(4 / 3) - k₁ / (x * (√2 + x) ^ 2) +
      m * (k₂ / 0.26) * (arctan (H / y) / (H * y) - 2 / q + (1.26 - x) * (2 + x ^ 2) / (x * q ^ 2)) := by
  intro x y q
  have hx : 0 < x := by positivity
  have hy : 0 < y := by positivity
  have hq0 : 0 < q := by simp only [q, x]; linarith
  have e : sideA'' m r H α = y * (-(4 * x / 3) - k₁ / (√2 + x) ^ 2) + k₂ * m *
      (x / 0.26 * (arctan (H / y) / H) - 2 * (y / 0.26) * (x / q)
        + (1.26 - x) / 0.26 * (y * (2 + x ^ 2) / q ^ 2)) := by
    simp only [sideA'', x, y, q]; ring
  rw [e]
  have : 0 < √2 + x := by positivity
  field_simp

/-- `sideA''` is the second derivative of `p_x` in `α`. -/
theorem second_is_deriv {m r H α : ℝ} (hr : 0 < r) (hH : 0 < H) (hH2 : H ^ 2 = 2 - r ^ 2)
    (hs : 0 < sin α) (hc : 0 < cos α) :
    HasDerivAt (sideA m r H) (sideA' m r H α) α ∧
      HasDerivAt (sideA' m r H) (sideA'' m r H α) α :=
  ⟨sideA_deriv hr hH hH2 hs hc, sideA'_deriv hr hH hH2 hs hc⟩

/-- "`θ/(Hy) = ∫₀¹ (y²+t²H²)⁻¹ dt ≤ 2/(3y²) + 1/(3q)`", where `q = y² + H²`. -/
theorem theta_integral {y H : ℝ} (hy : 0 < y) (hH : 0 < H) :
    arctan (H / y) / (H * y) = ∫ t in (0:ℝ)..1, (y ^ 2 + t ^ 2 * H ^ 2)⁻¹ ∧
    arctan (H / y) / (H * y) ≤ 2 / (3 * y ^ 2) + 1 / (3 * (y ^ 2 + H ^ 2)) := by
  constructor
  · have hd : ∀ t ∈ Set.uIcc (0:ℝ) 1,
        HasDerivAt (fun t => arctan (t * (H / y)) / (H * y)) (y ^ 2 + t ^ 2 * H ^ 2)⁻¹ t := by
      intro t _
      refine ((((hasDerivAt_id t).mul_const (H / y)).arctan).div_const (H * y)).congr_deriv ?_
      have : 0 < y ^ 2 + t ^ 2 * H ^ 2 := by positivity
      simp only [id]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
    · simp
    · apply Continuous.intervalIntegrable
      have hc : Continuous fun t : ℝ => y ^ 2 + t ^ 2 * H ^ 2 :=
        continuous_const.add ((continuous_pow 2).mul continuous_const)
      exact hc.inv₀ fun t => (by positivity : 0 < y ^ 2 + t ^ 2 * H ^ 2).ne'
  · rw [div_le_iff₀ (by positivity)]
    refine (arctan_le_aux (by positivity)).trans (le_of_eq ?_)
    field_simp

/-- "`y² ≥ q²/(2+q)` by `r ≥ r_x`", where `y² = r² - x²`. -/
theorem y_sq_ge {r x : ℝ} (hx : x ^ 2 < 2) (hr : 4 ≤ r ^ 2 * (4 - x ^ 2)) :
    (2 - x ^ 2) ^ 2 / (2 + (2 - x ^ 2)) ≤ r ^ 2 - x ^ 2 := by
  rw [div_le_iff₀ (by linarith)]; nlinarith

/-- "With `q₀ = 2 - 1.26²` one has `(1.26-x)(2+x²)/x ≤ (3/2.26)(q-q₀)`." -/
theorem linear_bound {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 1.26) :
    (1.26 - x) * (2 + x ^ 2) / x ≤ 3 / 2.26 * ((2 - x ^ 2) - (2 - 1.26 ^ 2)) := by
  rw [div_le_iff₀ (by linarith)]
  -- both sides have the factor `1.26 - x`; `(2+x²)/(x(1.26+x))` is largest at `x = 1`
  have h3 : 2 + x ^ 2 ≤ 3 / 2.26 * (1.26 + x) * x := by nlinarith
  have := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 h2)
  nlinarith

/-- "So the bracket is at most `(4/3 - q + (3/2.26)(q-q₀))/q²`." -/
theorem bracket_le {x y H : ℝ} (hy : 0 < y) (hH : 0 < H) (h1 : 1 ≤ x) (h2 : x ≤ 1.26)
    (hq : y ^ 2 + H ^ 2 = 2 - x ^ 2) (hyq : (2 - x ^ 2) ^ 2 / (2 + (2 - x ^ 2)) ≤ y ^ 2) :
    let q := 2 - x ^ 2
    arctan (H / y) / (H * y) - 2 / q + (1.26 - x) * (2 + x ^ 2) / (x * q ^ 2) ≤
      (4 / 3 - q + 3 / 2.26 * (q - (2 - 1.26 ^ 2))) / q ^ 2 := by
  intro q
  have hq0 : 0 < q := by simp only [q]; nlinarith
  have hT := (theta_integral hy hH).2
  rw [hq] at hT
  have hyi : 2 / (3 * y ^ 2) ≤ 2 * (2 + q) / (3 * q ^ 2) := by
    rw [div_le_iff₀ (by linarith)] at hyq
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hl := linear_bound h1 h2
  have e : (1.26 - x) * (2 + x ^ 2) / (x * q ^ 2) = (1.26 - x) * (2 + x ^ 2) / x / q ^ 2 := by
    field_simp
  have h3 : (1.26 - x) * (2 + x ^ 2) / x / q ^ 2 ≤ 3 / 2.26 * (q - (2 - 1.26 ^ 2)) / q ^ 2 := by
    gcongr
  rw [e]
  have e2 : (4 / 3 - q + 3 / 2.26 * (q - (2 - 1.26 ^ 2))) / q ^ 2 =
      2 * (2 + q) / (3 * q ^ 2) + 1 / (3 * q) - 2 / q + 3 / 2.26 * (q - (2 - 1.26 ^ 2)) / q ^ 2 := by
    field_simp; ring
  rw [e2]
  have : arctan (H / y) / (H * y) ≤ 2 / (3 * y ^ 2) + 1 / (3 * q) := hT
  linarith

/-- "This decreases in `q ≥ q₀` and is below `5.42` at `q₀`". -/
theorem bracket_num : AntitoneOn (fun q : ℝ => (4 / 3 - q + 3 / 2.26 * (q - (2 - 1.26 ^ 2))) / q ^ 2)
      (Set.Ici (2 - 1.26 ^ 2)) ∧
    ((4:ℝ) / 3 - (2 - 1.26 ^ 2) + 3 / 2.26 * ((2 - 1.26 ^ 2) - (2 - 1.26 ^ 2))) / (2 - 1.26 ^ 2) ^ 2 < 5.42 := by
  constructor
  · intro a ha b _ hab
    have ha0 : (0:ℝ) < a := lt_of_lt_of_le (by norm_num) (Set.mem_Ici.1 ha)
    have hb0 := ha0.trans_le hab
    have e : ∀ q : ℝ, 0 < q → (4 / 3 - q + 3 / 2.26 * (q - (2 - 1.26 ^ 2))) / q ^ 2 =
        (4 / 3 - 3 / 2.26 * (2 - 1.26 ^ 2)) * (1 / q) ^ 2 + (3 / 2.26 - 1) * (1 / q) := by
      intro q hq; field_simp; ring
    simp only
    rw [e a ha0, e b hb0]
    have h1 : 1 / b ≤ 1 / a := one_div_le_one_div_of_le ha0 hab
    have h0 : 0 ≤ 1 / b := by positivity
    have h2 : (1 / b) ^ 2 ≤ (1 / a) ^ 2 := by gcongr
    have c1 : (0:ℝ) ≤ 4 / 3 - 3 / 2.26 * (2 - 1.26 ^ 2) := by norm_num
    have c2 : (0:ℝ) ≤ 3 / 2.26 - 1 := by norm_num
    nlinarith [mul_le_mul_of_nonneg_left h2 c1, mul_le_mul_of_nonneg_left h1 c2]
  · norm_num

/-- "so the right side is negative." -/
theorem second_neg {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 1.26) :
    -(4 / 3) - k₁ / (x * (√2 + x) ^ 2) + k₂ / 0.26 * 5.42 < 0 := by
  have hk := kb
  have hw : √2 < 1.4143 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have hw0 := sqrt_nonneg 2
  have : (0.1429:ℝ) ≤ k₁ / (x * (√2 + x) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have a : (√2 + x) ^ 2 ≤ (2.6743 : ℝ) ^ 2 := by gcongr; linarith
    have : x * (√2 + x) ^ 2 ≤ 1.26 * 2.6743 ^ 2 := by gcongr
    linarith [hk.k1l]
  have : k₂ / 0.26 * 5.42 < 1.3492 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by norm_num)]; linarith [hk.k2u]
  linarith

/-! ### Fixed side -/

/-- The display for `(y/r) dp_x/dr`; `l` stands for `L(x)`. -/
theorem radial_display {l r x : ℝ} (hl : 0 ≤ l) (h0 : 0 < x) (hx : x < r) (hr : r ^ 2 < 2) :
    let y := √(r ^ 2 - x ^ 2)
    let q := 2 - x ^ 2
    x / 3 - k₁ * ((x * (√2 + 2 * r) / r ^ 2 - 1) / (√2 + r) ^ 2) - k₂ * l / (q * (1 + y / √q)) ≤
      y / r * sideP' l r x := by
  intro y q
  have hk := kb
  have hr0 : 0 < r := h0.trans hx
  have y0 : 0 < y := sqrt_pos.2 (by nlinarith)
  have H0 : 0 < √(2 - r ^ 2) := sqrt_pos.2 (by linarith)
  have y2 : y ^ 2 = r ^ 2 - x ^ 2 := sq_sqrt (by nlinarith)
  have H2 : √(2 - r ^ 2) ^ 2 = 2 - r ^ 2 := sq_sqrt (by linarith)
  have hw2 : √2 ^ 2 = 2 := by norm_num
  have hw0 : 0 < √2 := by positivity
  have hrw : r < √2 := lt_sqrt_of_sq_lt hr
  have hk1 : 0 < k₁ := by linarith [hk.k1l]
  have hk2 : 0 < k₂ := by linarith [hk.k2l]
  have hq : 0 < q := by simp only [q]; nlinarith
  have q0 : 0 < √q := sqrt_pos.2 hq
  have q2 : √q ^ 2 = q := sq_sqrt hq.le
  have hO : gapOmega r x ≤ 2 * (y * √(2 - r ^ 2) / ((r + x) * (√2 + r))) := by
    have := (arctan_lt_self (x := y * √(2 - r ^ 2) / ((r + x) * (√2 + r))) (by positivity)).le
    simp only [gapOmega]; linarith
  -- `θ ≥ sin θ = H/√q`
  have hT : √(2 - r ^ 2) / √q ≤ gapAng r x := by
    obtain ⟨a1, a2, a3⟩ := sin_gapAng h0 hx hr
    rw [div_le_iff₀ q0]
    calc √(2 - r ^ 2) = √q * sin (gapAng r x) := a1
      _ ≤ √q * gapAng r x := by gcongr; exact sin_le a2.le
      _ = _ := mul_comm _ _
  have e : y / r * sideP' l r x = x / 3 - k₁ * (y / r * ((√2 * x - r ^ 2) / (r * y * √(2 - r ^ 2) ^ 2)
      + gapOmega r x * r / √(2 - r ^ 2) ^ 3)) +
      k₂ * l * (-(1 / √(2 - r ^ 2) ^ 2) + gapAng r x * y / √(2 - r ^ 2) ^ 3) := by
    have y0' : √(r ^ 2 - x ^ 2) ≠ 0 := y0.ne'
    simp only [sideP', y]; field_simp
  rw [e]
  generalize √(2 - r ^ 2) = H at *
  generalize √2 = w at *
  have b1 : y / r * ((w * x - r ^ 2) / (r * y * H ^ 2) + gapOmega r x * r / H ^ 3) ≤
      (x * (w + 2 * r) / r ^ 2 - 1) / (w + r) ^ 2 := by
    have h1 : gapOmega r x * r / H ^ 3 ≤ 2 * (y * H / ((r + x) * (w + r))) * r / H ^ 3 := by gcongr
    refine (mul_le_mul_of_nonneg_left (add_le_add_right h1 _) (by positivity)).trans (le_of_eq ?_)
    have a4 : H ^ 2 = (w - r) * (w + r) := by rw [H2, ← hw2]; ring
    have hwr : 0 < w - r := sub_pos.2 hrw
    have y2' : y ^ 2 = (r - x) * (r + x) := by rw [y2]; ring
    have : 2 * (y * H / ((r + x) * (w + r))) * r / H ^ 3 = 2 * (r - x) * r / (y * H ^ 2 * (w + r)) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      field_simp
      linear_combination y2'
    rw [this, a4]
    field_simp
    ring
  have b2 : -(1 / (q * (1 + y / √q))) ≤ -(1 / H ^ 2) + gapAng r x * y / H ^ 3 := by
    have h1 : H / √q * y / H ^ 3 ≤ gapAng r x * y / H ^ 3 := by gcongr
    have hH : H ^ 2 = (√q - y) * (√q + y) := by
      rw [H2]; have : (√q - y) * (√q + y) = √q ^ 2 - y ^ 2 := by ring
      rw [this, q2, y2]; simp only [q]; ring
    have hqy : 0 < √q - y := by
      by_contra h
      have : (√q - y) * (√q + y) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by positivity)
      rw [← hH] at this; linarith [pow_pos H0 2]
    have h2 : H / √q * y / H ^ 3 - 1 / H ^ 2 = -(1 / (q * (1 + y / √q))) := by
      have e1 : H / √q * y / H ^ 3 - 1 / H ^ 2 = -((√q - y) / (√q * H ^ 2)) := by
        field_simp; ring
      have e2 : q * (1 + y / √q) = √q * (√q + y) := by
        nth_rewrite 1 [← q2]; field_simp
      rw [e1, e2, hH]
      field_simp
    linarith
  have d1 := mul_le_mul_of_nonneg_left b1 hk1.le
  have d2 := mul_le_mul_of_nonneg_left b2 (mul_nonneg hk2.le hl)
  have e3 : k₂ * l / (q * (1 + y / √q)) = k₂ * l * (1 / (q * (1 + y / √q))) := by ring
  rw [e3]
  linarith

/-- "The fraction after `k₁` decreases in `r`." -/
theorem fraction_anti {x r r' : ℝ} (h0 : 0 < x) (h : r ≤ r') (hx : x ≤ r) (hr' : r' ≤ 2 * x) :
    (x * (√2 + 2 * r') / r' ^ 2 - 1) / (√2 + r') ^ 2 ≤ (x * (√2 + 2 * r) / r ^ 2 - 1) / (√2 + r) ^ 2 := by
  have hr : 0 < r := h0.trans_le hx
  have hr1 : 0 < r' := hr.trans_le h
  have hw0 : 0 < √2 := by positivity
  have e : ∀ s : ℝ, 0 < s → x * (√2 + 2 * s) / s ^ 2 = x * √2 / s ^ 2 + 2 * x / s := by
    intro s hs; field_simp
  have a1 : x * √2 / r' ^ 2 ≤ x * √2 / r ^ 2 := by gcongr
  have a2 : 2 * x / r' ≤ 2 * x / r := by gcongr
  have a3 : 0 ≤ x * √2 / r ^ 2 + 2 * x / r - 1 := by
    have : 1 ≤ 2 * x / r := by rw [le_div_iff₀ hr]; linarith
    have : 0 ≤ x * √2 / r ^ 2 := by positivity
    linarith
  rw [e r hr, e r' hr1]
  exact div_le_div₀ a3 (by linarith) (by positivity) (by gcongr)

/-- "Use `L(x)/q ≤ max(0, 1-1.8(x-1))` by multiplication." -/
theorem L_div_le {x : ℝ} (h1 : 1 ≤ x) (hx : x ^ 2 < 2) :
    Lfun x / (2 - x ^ 2) ≤ max 0 (1 - 1.8 * (x - 1)) := by
  have hq : 0 < 2 - x ^ 2 := by linarith
  rw [div_le_iff₀ hq]
  unfold Lfun
  rcases le_total x 1.26 with h | h
  · rw [max_eq_left (div_nonneg (by linarith) (by norm_num))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hq.le)
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)) (sub_nonneg.2 h1)]
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
    positivity

/-- "At `r_ℓ` this gives the lower bound `x/3 - 0.44x + 0.178 - k₂ max(0,1-1.8(x-1))`, which is positive." -/
theorem lower_at_rl {x : ℝ} (h1 : 1 ≤ x) (hx : x ≤ √2) :
    x / 3 - 0.44 * x + 0.178 ≤ x / 3 - k₁ * ((x * (√2 + 2 * rl) / rl ^ 2 - 1) / (√2 + rl) ^ 2) ∧
    0 < x / 3 - 0.44 * x + 0.178 - k₂ * max 0 (1 - 1.8 * (x - 1)) := by
  have hk := kb
  have hw : √2 < 1.4143 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have hrl : 0 < rl := by linarith [rl_num.1]
  constructor
  · have a1 : k₁ * ((√2 + 2 * rl) / rl ^ 2 / (√2 + rl) ^ 2) ≤ 0.44 := by unfold rl; num_bound
    have a2 : 0.178 ≤ k₁ * (1 / (√2 + rl) ^ 2) := by unfold rl; num_bound
    have e : k₁ * ((x * (√2 + 2 * rl) / rl ^ 2 - 1) / (√2 + rl) ^ 2) =
        x * (k₁ * ((√2 + 2 * rl) / rl ^ 2 / (√2 + rl) ^ 2)) - k₁ * (1 / (√2 + rl) ^ 2) := by
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left a1 (by linarith : (0:ℝ) ≤ x)
    linarith
  · have k0 : 0 < k₂ := by linarith [hk.k2l]
    rcases max_cases (0:ℝ) (1 - 1.8 * (x - 1)) with ⟨h, -⟩ | ⟨h, h'⟩ <;> rw [h]
    · linarith
    · nlinarith [hk.k2u, mul_nonneg (sub_nonneg.2 hk.k2u.le) h'.le]

/-- "`p_ℓ(r) ≥ p_ℓ(r_ℓ) > 0.02079 > 0.02063 > p_1(r)`, so by concavity `p_x ≥ p_1 > 0` for `1 ≤ x ≤ ℓ`." -/
theorem sideP_ge_one_pos {r x : ℝ} (h1 : rl ≤ r) (h2 : r < √2) (hx : 1 ≤ x) (hx' : x ≤ 1.2315) :
    sideP (Lfun 1) r 1 ≤ sideP (Lfun x) r x ∧ 0 < sideP (Lfun 1) r 1 :=
  ⟨sideP_ge_one h1 h2 hx hx', sideP_one_pos h1 h2⟩

/-- "For `x ≥ ℓ` drop the term with `L` to get `p_x ≥ y(x/3 - k₁/(x(√2+x))) > 0`." -/
theorem sideP_drop {r x : ℝ} (hx : 1.2315 ≤ x) (hxr : x < r) (hr : r ^ 2 < 2) :
    √(r ^ 2 - x ^ 2) * (x / 3 - k₁ / (x * (√2 + x))) ≤ sideP (Lfun x) r x ∧
    0 < √(r ^ 2 - x ^ 2) * (x / 3 - k₁ / (x * (√2 + x))) := by
  have hk := kb
  have h0 : 0 < x := by linarith
  have hr0 : 0 < r := h0.trans hxr
  have y0 : 0 < √(r ^ 2 - x ^ 2) := sqrt_pos.2 (by nlinarith)
  have H0 : 0 < √(2 - r ^ 2) := sqrt_pos.2 (by linarith)
  have hwl : 1.4142 < √2 := lt_sqrt_of_sq_lt (by norm_num)
  have hk1 : 0 < k₁ := by linarith [hk.k1l]
  have hk2 : 0 < k₂ := by linarith [hk.k2l]
  constructor
  · have hO : gapOmega r x / √(2 - r ^ 2) ≤ √(r ^ 2 - x ^ 2) / (x * (√2 + x)) := by
      rw [div_le_iff₀ H0]
      have := (arctan_lt_self (x := √(r ^ 2 - x ^ 2) * √(2 - r ^ 2) / ((r + x) * (√2 + r)))
        (by positivity)).le
      calc gapOmega r x ≤ 2 * (√(r ^ 2 - x ^ 2) * √(2 - r ^ 2) / ((r + x) * (√2 + r))) := by
            unfold gapOmega; linarith
        _ ≤ 2 * (√(r ^ 2 - x ^ 2) * √(2 - r ^ 2) / ((x + x) * (√2 + x))) := by gcongr
        _ = _ := by field_simp; ring
    have h3 : 0 ≤ k₂ * Lfun x * (gapAng r x / √(2 - r ^ 2)) := by
      have : 0 ≤ Lfun x := le_max_right _ _
      have : 0 ≤ gapAng r x := arctan_nonneg.2 (by positivity)
      positivity
    have h4 := mul_le_mul_of_nonneg_left hO hk1.le
    have e : √(r ^ 2 - x ^ 2) * (x / 3 - k₁ / (x * (√2 + x))) =
        x * √(r ^ 2 - x ^ 2) / 3 - k₁ * (√(r ^ 2 - x ^ 2) / (x * (√2 + x))) := by ring
    rw [e]; unfold sideP; linarith
  · refine mul_pos y0 (sub_pos.2 ?_)
    rw [div_lt_iff₀ (by positivity)]
    have : (1.2315:ℝ) ^ 2 * (1.4142 + 1.2315) ≤ x ^ 2 * (√2 + x) := by gcongr
    have e : x / 3 * (x * (√2 + x)) = x ^ 2 * (√2 + x) / 3 := by ring
    rw [e]; linarith [hk.k1u]

/-! ### Two contacts -/

/-- "`tan ψ = √2/h` with `h = √(2-x²)`, the volume is `(√2/3) x h`": the volume of the pyramid over the triangle
`1, 1, x` (half-lengths) with apex height `√(2-r²)`, `r = 2/√(4-x²)`; its base has area `x√(4-x²)`. -/
theorem star_volume {x : ℝ} (h0 : 0 < x) (hx : x ^ 2 < 2) :
    tan (psi x) = √2 / √(2 - x ^ 2) ∧
    x * √(4 - x ^ 2) * √(2 - (2 / √(4 - x ^ 2)) ^ 2) / 3 = √2 / 3 * x * √(2 - x ^ 2) := by
  refine ⟨tan_arctan _, ?_⟩
  have s1 : 0 < √(4 - x ^ 2) := sqrt_pos.2 (by linarith)
  have s2 : √(4 - x ^ 2) ^ 2 = 4 - x ^ 2 := sq_sqrt (by linarith)
  have : √(2 - (2 / √(4 - x ^ 2)) ^ 2) = √2 * √(2 - x ^ 2) / √(4 - x ^ 2) := by
    rw [← sqrt_mul (by norm_num), ← sqrt_div (by nlinarith)]
    congr 1
    rw [div_pow, s2]
    have : 4 - x ^ 2 ≠ 0 := by linarith
    field_simp; ring
  rw [this]; field_simp

/-- The display for `h(4-x²)/√2 · d/dx (G_* - jψ)`, for `x < 1.26` (with the term `1_{x<1.26}`) and beyond. -/
theorem star_display (j : ℝ) {x : ℝ} (h0 : 0 < x) (hx : x ^ 2 < 2) (hP : x ≠ 1.26) :
    ∃ D : ℝ, HasDerivAt (fun x => star (Lfun x) x - j * psi x) D x ∧
      √(2 - x ^ 2) * (4 - x ^ 2) / √2 * D =
        2 / 3 * (1 - x ^ 2) * (4 - x ^ 2) + (4 - 2 * √2) * k₁ - k₁ * x * (1 - x / √2) - 4 * k₂
          + k₂ * x * Lfun x - j * x
          - (if x < 1.26 then k₂ / (0.26 * √2) * √(2 - x ^ 2) * (4 - x ^ 2) * psi x else 0) := by
  have h1 : 0 < √(2 - x ^ 2) := sqrt_pos.2 (by linarith)
  have h4 : 0 < 4 - x ^ 2 := by linarith
  have hw : 0 < √2 := by positivity
  have hw2 : √2 ^ 2 = 2 := by norm_num
  have i1 : 1 / √2 = √2 / 2 := by
    rw [div_eq_div_iff hw.ne' two_ne_zero]; linear_combination -hw2
  have i2 : x / √2 = x * (√2 / 2) := by rw [← i1]; ring
  have i3 : k₂ / (0.26 * √2) = k₂ / 0.26 * (√2 / 2) := by rw [← i1]; field_simp
  have key : ∀ m : ℝ, √(2 - x ^ 2) * (4 - x ^ 2) / √2 * (√2 / (√(2 - x ^ 2) * (4 - x ^ 2)) * RR m j x)
      = RR m j x := by intro m; field_simp
  rcases lt_or_gt_of_ne hP with h | h
  · refine ⟨_, (star_deriv 1 j h0 hx).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [Iio_mem_nhds h] with s hs
      rw [gapLfun_one (Set.mem_Iio.1 hs).le]
    · rw [key, ite_eq_left h, gapLfun_one h.le, i2, i3]; unfold RR; ring
  · refine ⟨_, (star_deriv 0 j h0 hx).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [Ioi_mem_nhds h] with s hs
      rw [Lfun_zero (Set.mem_Ioi.1 hs).le]
    · rw [key, ite_eq_right (not_lt.2 h.le), Lfun_zero h.le, i2]; unfold RR; ring

/-- "`-(h(4-x²)ψ)' = (x(4-x²)/h + 2xh)ψ - √2 x`". -/
theorem last_deriv {x : ℝ} (hx : x ^ 2 < 2) :
    HasDerivAt (fun x => -(√(2 - x ^ 2) * (4 - x ^ 2) * psi x))
      ((x * (4 - x ^ 2) / √(2 - x ^ 2) + 2 * x * √(2 - x ^ 2)) * psi x - √2 * x) x := by
  have h1 : 0 < √(2 - x ^ 2) := sqrt_pos.2 (by linarith)
  have s2 : √(4 - x ^ 2) ^ 2 = 4 - x ^ 2 := sq_sqrt (by linarith)
  have h4 : 0 < 4 - x ^ 2 := by linarith
  have hq := (hasDerivAt_pow 2 x).const_sub 4
  refine ((((dH hx).mul hq).mul (psi_deriv hx)).neg).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [s2]; push_cast; field_simp; ring

/-! ### Conclusion for type 3 -/

/-- "If `r < r_ℓ`, all half-lengths are at most `t = 2√(1-1/r²) < ℓ`." The hypothesis is `r ≥ r_x`. -/
theorem half_lengths_le {r x : ℝ} (hr : 1 < r) (h1 : r < rl) (hx : 4 ≤ r ^ 2 * (4 - x ^ 2)) :
    x ≤ 2 * √(1 - 1 / r ^ 2) ∧ 2 * √(1 - 1 / r ^ 2) < 1.2315 := by
  have hr2 : 0 < r ^ 2 := by positivity
  have h3 : 0 ≤ 1 - 1 / r ^ 2 := by
    rw [sub_nonneg, div_le_one hr2]; nlinarith
  constructor
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_sqrt h3]
    have : 4 / r ^ 2 ≤ 4 - x ^ 2 := by rw [div_le_iff₀ hr2]; linarith
    have e : (2:ℝ) ^ 2 * (1 - 1 / r ^ 2) = 4 - 4 / r ^ 2 := by ring
    linarith
  · have h5 : r ^ 2 < rl ^ 2 := by gcongr
    have h6 := rl_sq
    have h7 : 1 - 1 / r ^ 2 < (1.2315 / 2) ^ 2 := by
      have : (4 - 1.2315 ^ 2) / 4 < 1 / r ^ 2 := by rw [lt_div_iff₀ hr2]; nlinarith
      linarith
    have := sqrt_lt_sqrt h3 h7
    rw [sqrt_sq (by norm_num)] at this
    linarith

/-- "`H/θ = √q sin θ/θ`" -/
theorem H_div_theta {r x : ℝ} (hx : 0 < x) (hr : x < r) (h2 : r ^ 2 < 2) :
    √(2 - r ^ 2) / gapAng r x = √(2 - x ^ 2) * (sin (gapAng r x) / gapAng r x) := by
  rw [(sin_gapAng hx hr h2).1]; ring

/-- "`arcsin(ℓ/√2) > π/3`" -/
theorem arcsin_l : π / 3 < arcsin (1.2315 / √2) := by
  have hw : (0:ℝ) < √2 := by positivity
  have hw2 : √2 ^ 2 = 2 := by norm_num
  have h3 : √3 ^ 2 = 3 := by norm_num
  have h30 := sqrt_nonneg 3
  rw [← arcsin_sin (x := π / 3) (by linarith [pi_pos]) (by linarith [pi_pos]), sin_pi_div_three]
  refine strictMonoOn_arcsin ⟨by linarith, by nlinarith⟩ ⟨?_, ?_⟩ ?_
  · have : (0:ℝ) ≤ 1.2315 / √2 := by positivity
    linarith
  · rw [div_le_one hw]; nlinarith
  · rw [lt_div_iff₀ hw]; nlinarith [mul_nonneg h30 hw.le, mul_pow √3 √2 2]

/-- "At this `r`" (`r₂ = 2ℓ²/√(4ℓ²-1)`) "one has `p_1 > 0.0093` and `p_x > 0.0225` on `[ℓ,u]`". The second
bound at `ℓ`, `1.26`, `u`; between them by concavity (`sideP_big`, here with a margin). -/
theorem at_r2 : 0.0093 < sideP (Lfun 1) r2 1 ∧ 0.0225 < sideP (Lfun 1.2315) r2 1.2315 ∧
    0.0225 < sideP (Lfun 1.26) r2 1.26 ∧ 0.0225 < sideP (Lfun 1.3254) r2 1.3254 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> num_bound

/-- the last display: `(0.0225 + 0.0093/2) H/θ ≥ 0.02715 · (2/π)√(2-u²) > ρ` -/
theorem last_display {r x : ℝ} (hx : 0 < x) (hx' : x ≤ 1.3254) (hr : x < r) (h2 : r ^ 2 < 2) :
    (0.0225 + 0.0093 / 2) * (√(2 - r ^ 2) / gapAng r x) ≥ 0.02715 * (2 / π * √(2 - 1.3254 ^ 2)) ∧
    0.02715 * (2 / π * √(2 - 1.3254 ^ 2)) > 0.00815 := by
  constructor
  · obtain ⟨a1, a2, a3⟩ := sin_gapAng hx hr h2
    have h := mul_le_sin a2.le a3.le
    have e : (0.0225 + 0.0093 / 2 : ℝ) = 0.02715 := by norm_num
    rw [e, ge_iff_le]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [le_div_iff₀ a2, a1]
    have : √(2 - 1.3254 ^ 2) ≤ √(2 - x ^ 2) := sqrt_le_sqrt (by nlinarith)
    calc 2 / π * √(2 - 1.3254 ^ 2) * gapAng r x = √(2 - 1.3254 ^ 2) * (2 / π * gapAng r x) := by ring
      _ ≤ √(2 - x ^ 2) * sin (gapAng r x) := by gcongr
  · num_bound

end KeplerHand.Vol
