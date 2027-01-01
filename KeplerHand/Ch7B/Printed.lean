module

public import KeplerHand.Ch7B
public import KeplerHand.Ch7B.ScalarHeight

/-! Section 7.3 and 7.4 of the paper: the printed numbers and formulas that are used only inside the
proofs of `Ch7B`, or that the proofs do not need in the printed form. Nothing depends on this file. -/

@[expose] public section

open Real Set
namespace KeplerHand.Ch7B.Printed

/-! ### 7.3, the coefficient on the remaining side vanishes -/

/-- `t = 2 S(θ) - 1` and `b_i = β(θ)` -/
theorem dot_angle {h θ φ r : ℝ} (h0 : 0 < h) (h1 : h < 1) (H : IsComp θ φ r) :
    circT h θ = 2 * circS h θ - 1 ∧
      sgnAng (circT h θ) (circT h φ) (circT h r) = circB h θ :=
  ⟨circT_eq h θ, (circleFormulas h θ φ r h0 h1 H).2.2.1⟩

/-- `Y ≥ (2.46/2.218)³ - 1 > .36` -/
theorem switch_36 : 0.36 < (2.46 / 2.218 : ℝ) ^ 3 - 1 := by norm_num

/-- the printed form `2.46 (b_j + b_k) + ...` of `R^*` -/
theorem Rstar_form (t X Y : ℝ) : Rstar t X Y = 2.46 * (sgnAng X Y t + sgnAng Y t X)
    + 1.79 * (1 + t) ^ (1 / 3 : ℝ) * sgnAng t X Y - 3.46 * Astar - 0.78 * (0.5 - t) := by
  unfold Rstar sgnAng; ring

/-- `m(X) = .925 + .46 (b_j - 𝒜)` -/
noncomputable def mm (b : ℝ) : ℝ := 0.925 + 0.46 * (b - Astar)

/-- "The actual score differs by `2.50 a + c m(X) + b m(Y)`" when both coefficients vanish. -/
theorem score_diff {a b c t X Y : ℝ} (h1 : coefFL a c X = 0) (h2 : coefFL a b Y = 0) :
    insScoreOut a b c t X Y =
      Rstar t X Y + (2.50 * a + c * mm (sgnAng X Y t) + b * mm (sgnAng Y t X)) := by
  unfold insScoreOut Rstar insC insD mm
  rw [h1, h2]
  unfold sgnAng; ring

/-- "Both `m`'s are positive since `1 + .36 - .63 - .39 > 0`" -/
theorem m_num : (0 : ℝ) < 1 + 0.36 - 0.63 - 0.39 := by norm_num

/-- `N` increases with `Y` -/
theorem N_mono {k X Y Y' t : ℝ} (hk : k ≤ 1 + t / 3) (hk0 : 0 ≤ k) (X0 : 0.5 ≤ X) (X1 : X ≤ 0.63)
    (t1 : t ≤ 0.39) (h : Y ≤ Y') : NN k X Y t ≤ NN k X Y' t := by
  have : k * (1 + X) ≤ 1.13 * 1.63 := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have := mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 this)
  unfold NN; linarith

/-- the coefficients of the expansion in powers of `X - .5` -/
noncomputable def ff (Y t : ℝ) : ℝ := 2.46 * (Y - 0.5 * t) - 1.3425 * (1 + t / 3) * (0.5 + Y - t)
noncomputable def gg (Y t : ℝ) : ℝ := -2.46 * t + 0.895 * (1 + t / 3) * (1 + t - Y)

/-- "expand the new expression as `f(t) + g(t)(X-.5) + .895 (1+t/3)(X-.5)²`" -/
theorem expand (X Y t : ℝ) : NN (1 + t / 3) X Y t =
    ff Y t + gg Y t * (X - 0.5) + 0.895 * (1 + t / 3) * (X - 0.5) ^ 2 := by unfold NN ff gg; ring

/-- `f > -.311, -.176` -/
theorem f_gt (t : ℝ) : -0.311 < ff 0.36 t ∧ -0.176 < ff 0.5 t := by
  unfold ff; constructor
  · nlinarith [sq_nonneg (t - 0.329)]
  · nlinarith [sq_nonneg (t - 0.4163)]

/-- `g` decreases on the range -/
theorem g_anti {Y s t : ℝ} (Y0 : 0.36 ≤ Y) (s0 : -0.207 ≤ s) (st : s ≤ t) (t1 : t ≤ 0.39) :
    gg Y t ≤ gg Y s := by
  unfold gg
  nlinarith [mul_nonneg (sub_nonneg.2 st) (show 0 ≤ 0.78 - s - t by linarith)]

/-- to a value above `.08`, `-.06` -/
theorem g_end : 0.08 < gg 0.36 0.39 ∧ -0.06 < gg 0.5 0.39 := by unfold gg; norm_num

/-- "the possible loss is below `.06²/(4(.8))`", giving `-.180` from `-.176` -/
theorem g_loss {x : ℝ} : -(0.06 ^ 2 / (4 * 0.8)) ≤ -0.06 * x + 0.8 * x ^ 2 ∧
    (-0.180 : ℝ) < -0.176 - 0.06 ^ 2 / (4 * 0.8) := by
  constructor
  · nlinarith [sq_nonneg (x - 0.0375)]
  · norm_num

/-- "`F_* > .424` by the height bound before clipping" -/
theorem F_424 {t X Y : ℝ} (H : HeightGe 0.63 t X Y) (t0 : t ≤ 0) (X1 : X ≤ 0.63) (Y1 : Y ≤ 0.63) :
    0.424 < √(gramD t X Y) := by
  have e : 0.1369 ≤ (1 - X) * (1 - Y) := by nlinarith [mul_nonneg (sub_nonneg.2 X1) (sub_nonneg.2 Y1)]
  have : 0.1369 ≤ (1 - t) * (1 - X) * (1 - Y) := by nlinarith [mul_nonneg (neg_nonneg.2 t0) (e.trans' (by norm_num))]
  refine Real.lt_sqrt_of_sq_lt ?_
  have := H.2
  norm_num at *; linarith

/-- the costs `1.32` and `1.00`: `N/(F_* (1-X²))` with `1 - X² ≥ .6031` -/
theorem cost_num : 0.331 / (0.424 * 0.6031) < (1.32 : ℝ) ∧ 0.331 / (0.59 * 0.6031) < (1.00 : ℝ) ∧
    0.180 / (0.45 * 0.6031) < (1.00 : ℝ) := by norm_num

/-- "`F_* ≤ √(1-X²) < .87`" -/
theorem F_87 {t X Y : ℝ} (X0 : 0.5 ≤ X) (Y1 : Y ^ 2 ≤ 1) (X1 : X ≤ 1) :
    √(gramD t X Y) ≤ √(1 - X ^ 2) ∧ √(1 - X ^ 2) < 0.87 := by
  constructor
  · refine Real.sqrt_le_sqrt ?_
    unfold gramD
    nlinarith [sq_nonneg (t - X * Y), mul_nonneg (sq_nonneg Y) (show 0 ≤ 1 - X ^ 2 by nlinarith)]
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith

/-- `m > .70` and `m > .58` with `b_j ≥ arctan(.87/.87), arctan(.48/.87)` -/
theorem m_vals : 0.70 < mm (arctan (0.87 / 0.87)) ∧ 0.58 < mm (arctan (0.48 / 0.87)) := by
  have a : 0.75 ≤ arctan (0.87 / 0.87 : ℝ) := by num_bound
  have b : 0.503 ≤ arctan (0.48 / 0.87 : ℝ) := by num_bound
  unfold mm; constructor <;> linarith [Astar_lt]

/-- "These cover the costs with `X - .5 ≤ (a+c)/2`, `Y - .5 ≤ (a+b)/2`, using `2.50 a` for the common part" -/
theorem cover {a b c x y C m₁ m₂ : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c)
    (hx : x ≤ (a + c) / 2) (hy : y ≤ (a + b) / 2)
    (h : C = 1.32 ∧ 0.70 ≤ m₁ ∧ 0.70 ≤ m₂ ∨ C = 1.00 ∧ 0.58 ≤ m₁ ∧ 0.58 ≤ m₂) :
    C * x + C * y ≤ 2.50 * a + c * m₁ + b * m₂ := by
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;>
    linarith [mul_le_mul_of_nonneg_left h1 c0, mul_le_mul_of_nonneg_left h2 b0]

/-- `sgnAng t X Y`, `ang t X Y` at `t = 0`, `X = Y = .5` -/
theorem ang_half : ang 0 0.5 0.5 = π - Astar := by
  have e : √(1 - (0.5:ℝ) ^ 2) * √(1 - 0.5 ^ 2) = 3 / 4 := by
    rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  unfold ang Astar
  rw [e, ← arccos_neg]; norm_num

/-- `R₀^* = 1.46 (π - 2𝒜) - (3𝒜 - π) - .39 > .051` -/
theorem Rstar0 : Rstar 0 0.5 0.5 = 1.46 * (π - 2 * Astar) - (3 * Astar - π) - 0.39 ∧
    0.051 < 1.46 * (π - 2 * Astar) - (3 * Astar - π) - 0.39 := by
  have e : Rstar 0 0.5 0.5 = 1.46 * (π - 2 * Astar) - (3 * Astar - π) - 0.39 := by
    unfold Rstar; rw [sgn_half, ang_half]; ring
  exact ⟨e, e ▸ Rstar_zero⟩

/-- "For `t ≤ 0` one has `F_*² = .5 + .5t - t² > .35`, so `|b_i| < .35`" -/
theorem b_35 {t : ℝ} (t0 : -0.207 ≤ t) (t1 : t ≤ 0) :
    0.35 < gramD t 0.5 0.5 ∧ |sgnAng t 0.5 0.5| < 0.35 := by
  have D : 0.3536 ≤ gramD t 0.5 0.5 := by
    rw [gram_half]; nlinarith [mul_nonneg (sub_nonneg.2 t0) (neg_nonneg.2 t1)]
  refine ⟨by linarith, ?_⟩
  rw [sgnArctan _ _ _ (tri_half t0 (by linarith)), show rdot t 0.5 0.5 = t by unfold rdot; ring]
  have F : 0.594 < √(gramD t 0.5 0.5) := Real.lt_sqrt_of_sq_lt (by norm_num; linarith)
  have F0 : 0 < √(gramD t 0.5 0.5) := by linarith
  have x0 : t / √(gramD t 0.5 0.5) ≤ 0 := div_nonpos_of_nonpos_of_nonneg t1 F0.le
  have x1 : -0.35 < t / √(gramD t 0.5 0.5) := by rw [lt_div_iff₀ F0]; linarith
  have le : arctan (-(t / √(gramD t 0.5 0.5))) ≤ -(t / √(gramD t 0.5 0.5)) := by
    have := arctan_le_self (x := -(t / √(gramD t 0.5 0.5))) (by linarith)
    exact this
  rw [arctan_neg] at le
  rw [abs_lt]
  exact ⟨by linarith, (show arctan (t / √(gramD t 0.5 0.5)) ≤ 0 by
    simpa using arctan_strictMono.monotone x0).trans_lt (by norm_num)⟩

/-- `F_*(t) ≤ 1/√2` for `t ≤ 0` and `F_*(t) ≥ 1/√2` for `0 ≤ t ≤ .39` -/
theorem F_side {t : ℝ} (t1 : t ≤ 0.39) :
    (t ≤ 0 → √(gramD t 0.5 0.5) ≤ 1 / √2) ∧ (0 ≤ t → 1 / √2 ≤ √(gramD t 0.5 0.5)) := by
  rw [gram_half, ← Real.sqrt_one, ← Real.sqrt_div' _ (by norm_num)]
  exact ⟨fun h => Real.sqrt_le_sqrt (by nlinarith), fun h => Real.sqrt_le_sqrt (by nlinarith)⟩

/-- `t + L/√2 ≥ 0` on both sides -/
theorem disp' {t : ℝ} (t0 : -0.207 ≤ t) (t1 : t ≤ 0.39) :
    0 ≤ t + (ang t 0.5 0.5 - ang 0 0.5 0.5) / √2 := by
  have s : 0 < √2 := by positivity
  have := div_nonneg (disp t0 t1) s.le
  rwa [add_div, mul_div_cancel_left₀ _ s.ne', add_comm] at this

/-- `2.46 - 1.79 - .78/√2 ≥ 0`, and the last quadratic on `[-.56, 0]` -/
theorem last_num : 0 < 2.46 - 1.79 - 0.78 / √2 ∧
    ∀ L : ℝ, -0.56 ≤ L → L ≤ 0 → 0 < 0.051 + 0.119 * L + 0.064 * L ^ 2 := by
  constructor
  · num_bound
  · intro L h0 h1
    nlinarith [mul_nonneg (sub_nonneg.2 h0) (neg_nonneg.2 h1), sq_nonneg (L + 0.56)]

/-! ### 7.3, the remaining branch -/

/-- The expression to be estimated on the branch, with `X` at its contact. -/
theorem branch {a b c h θ φ r : ℝ}
    (h1 : 2.46 + 0.46 * c ≤ lamFL a c * (1 + circT h φ) ^ (1/3 : ℝ))
    (h2 : lamFL a b * (1 + circT h r) ^ (1/3 : ℝ) ≤ 2.46 + 0.46 * b) :
    scoreC a b c h θ φ r = (2.46 + 0.46 * c) * circB h φ + lamFL a b * Yh h r + 1.79 * Yh h θ
      - 0.78 * (0.5 - circT h θ) - (3.46 + 0.46 * (b + c)) * Astar + 2.50 * a + 0.925 * (b + c) := by
  have e (x : ℝ) : 1 + circT h x = 2 * circS h x := by rw [circT_eq]; ring
  unfold scoreC edgeTerm cubeEdge Yh
  rw [max_eq_right (sub_nonpos.2 h1), max_eq_left (sub_nonneg.2 h2), e θ, e r]; ring

/-- `h² ≤ (1+t)/2 < .695`, hence `h < .834` -/
theorem h_834 {h θ : ℝ} (h0 : 0 < h) (h1 : h < 1) (t : circT h θ < 0.39) :
    h ^ 2 ≤ (1 + circT h θ) / 2 ∧ (1 + circT h θ) / 2 < 0.695 ∧ h < 0.834 := by
  have a : h ^ 2 ≤ (1 + circT h θ) / 2 := by
    rw [circT_eq, circS]; nlinarith [mul_nonneg (show 0 ≤ 1 - h ^ 2 by nlinarith) (sq_nonneg (sin θ))]
  exact ⟨a, by linarith, by nlinarith⟩

theorem arccos_bd {h c y : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) (c0 : 0 ≤ c) (hy : arccos √(c / 1.2062) < y) :
    arccos √(c / (2 * (1 - h ^ 2))) < y := by
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have p1 : 2 * (1 - h ^ 2) ≤ 1.2062 := by nlinarith
  refine (arccos_le_arccos (Real.sqrt_le_sqrt ?_)).trans_lt hy
  exact div_le_div_of_nonneg_left c0 (by linarith) p1

theorem abs_le_arccos {h x c : ℝ} (h0 : 0 < h) (h1 : h < 1) (hx : |x| < π / 2) (hc : circT h x ≤ 1 - c) :
    |x| ≤ arccos √(c / (2 * (1 - h ^ 2))) := by
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have c0 : 0 < cos |x| := cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg x, pi_pos], hx⟩
  have : √(c / (2 * (1 - h ^ 2))) ≤ cos |x| := by
    refine Real.sqrt_le_iff.2 ⟨c0.le, ?_⟩
    rw [div_le_iff₀ (by linarith), cos_abs]; unfold circT at hc; linarith
  have := arccos_le_arccos this
  rwa [arccos_cos (abs_nonneg x) (by linarith [pi_pos])] at this

/-- `|θ| ≤ arccos √(.61/(2p)) < .78`, and `θ > -.398` since the two positive partners are bounded by
`arccos √(.37/(2p))` -/
theorem theta_range {h θ φ r : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) (C : IsComp θ φ r)
    (t1 : circT h θ < 0.39) (X1 : circT h φ ≤ 0.63) (Y1 : circT h r ≤ 0.63) :
    |θ| ≤ arccos √(0.61 / (2 * (1 - h ^ 2))) ∧ arccos √(0.61 / (2 * (1 - h ^ 2))) < 0.78 ∧
    φ ≤ arccos √(0.37 / (2 * (1 - h ^ 2))) ∧ r ≤ arccos √(0.37 / (2 * (1 - h ^ 2))) ∧ -0.398 < θ := by
  have h0 : 0 < h := by linarith
  have A := (le_abs_self φ).trans (abs_le_arccos (c := 0.37) h0 h1 C.2.1 (by linarith))
  have B := (le_abs_self r).trans (abs_le_arccos (c := 0.37) h0 h1 C.2.2.1 (by linarith))
  have K : arccos √(0.37 / (2 * (1 - h ^ 2))) < 0.9841 := arccos_bd hh h1 (by norm_num) (by num_bound)
  refine ⟨abs_le_arccos h0 h1 C.1 (by linarith), arccos_bd hh h1 (by norm_num) (by num_bound), A, B, ?_⟩
  have := C.2.2.2
  have : 3.1415 < π := pi_gt_d4
  norm_num at *; linarith

/-- "`π/2 - φ` is at most `arcsin(.5/√p) < 1.135`" -/
theorem compl_phi {h φ : ℝ} (h0 : 0 < h) (hs : h ^ 2 < 0.695) (φ0 : 0 ≤ φ) (φ1 : φ ≤ π / 2)
    (X0 : 0.5 ≤ circT h φ) : π / 2 - φ ≤ insQ h ∧ insQ h ≤ 1.135 := by
  refine ⟨?_, insQ_le hs⟩
  have p : 0 < √(1 - h ^ 2) := Real.sqrt_pos.2 (by linarith)
  unfold insQ
  rw [le_arcsin_iff_sin_le' ⟨by linarith [pi_pos], by linarith⟩, sin_pi_div_two_sub, le_div_iff₀ p]
  refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  unfold circT at X0; norm_num at *; linarith

/-- the two partial derivatives of `λ` have absolute values below `.04`, `.25` -/
theorem lam_partials {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (s : a + b ≤ 0.26) :
    (∃ d, HasDerivAt (fun b => lamFL a b) d b ∧ |d| < 0.04) ∧
      ∃ d, HasDerivAt (fun a => lamFL a b) d a ∧ |d| < 0.25 := by
  have g0 : 0 < 1 + (a + b) / 2 := by positivity
  have y1 : 1 ≤ (1 + (a + b) / 2) ^ (1 / 3 : ℝ) := one_le_rpow (by linarith) (by norm_num)
  have d0 : 0 < 6 * (1 + (a + b) / 2) := by positivity
  have L : 0.33 ≤ (2.218 + 0.14 * a + 0.36 * b) / (6 * (1 + (a + b) / 2)) := by
    rw [le_div_iff₀ d0]; nlinarith
  have U : (2.218 + 0.14 * a + 0.36 * b) / (6 * (1 + (a + b) / 2)) ≤ 0.37 := by
    rw [div_le_iff₀ d0]; nlinarith
  have f1 : HasDerivAt (fun x => 2.218 + 0.14 * a + 0.36 * x) 0.36 b :=
    (((hasDerivAt_id b).const_mul (0.36:ℝ)).const_add (2.218 + 0.14 * a)).congr_deriv (by ring)
  have g1 : HasDerivAt (fun x => (a + x) / 2) (1 / 2) b := ((hasDerivAt_id b).const_add a).div_const 2
  have f2 : HasDerivAt (fun x => 2.218 + 0.14 * x + 0.36 * b) 0.14 a :=
    ((((hasDerivAt_id a).const_mul (0.14:ℝ)).const_add 2.218).add_const (0.36 * b)).congr_deriv (by ring)
  have g2 : HasDerivAt (fun x => (x + b) / 2) (1 / 2) a := ((hasDerivAt_id a).add_const b).div_const 2
  refine ⟨⟨_, lam_deriv f1 g1 g0, ?_⟩, ⟨_, lam_deriv f2 g2 g0, ?_⟩⟩
  · refine (slope y1 (k := 0.03) (abs_le.2 ⟨by linarith, by linarith⟩)).trans_lt (by norm_num)
  · refine (slope y1 (k := 0.24) (abs_le.2 ⟨by linarith, by linarith⟩)).trans_lt (by norm_num)

/-- "Since `|Y_h(r)| < 2`, the coefficient of increase in `b` is positive" -/
theorem b_coeff {Y : ℝ} (hY : |Y| < 2) : 0 < 0.925 - 0.46 * Astar - 0.04 * |Y| ∧ 0.25 * |Y| < 0.50 := by
  constructor <;> linarith [Astar_lt]

/-- The derivative of the angular terms for variation of `X`. With `X = circT h φ` and
`dX/dφ = 2 √((1-X)(1+X-2h²))`, the derivative in `φ` is `dX/dφ` times the printed quotient. -/
theorem X_partial {h θ φ c l : ℝ} (h0 : 0 < h) (h1 : h < 1) (φ0 : 0 < φ) (φ1 : φ < π / 2)
    (r1 : |π / 2 - φ - θ| < π / 2) :
    HasDerivAt (circT h) (2 * √((1 - circT h φ) * (1 + circT h φ - 2 * h ^ 2))) φ ∧
    0 < 2 * √((1 - circT h φ) * (1 + circT h φ - 2 * h ^ 2)) ∧
    HasDerivAt (fun φ => (2.46 + 0.46 * c) * circB h φ + l * Yh h (π / 2 - φ - θ))
      (((2.46 + 0.46 * c) * h / circS h φ - l * Y1 (1/3) h (π / 2 - φ - θ))
        / (2 * √((1 - circT h φ) * (1 + circT h φ - 2 * h ^ 2)))
        * (2 * √((1 - circT h φ) * (1 + circT h φ - 2 * h ^ 2)))) φ := by
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have c0 : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, φ1⟩
  have s2 : 0 < sin (2 * φ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have rt : √((1 - circT h φ) * (1 + circT h φ - 2 * h ^ 2)) = (1 - h ^ 2) * sin (2 * φ) := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), sin_two_mul]
    rw [show 1 + circT h φ - 2 * h ^ 2 = 2 * (1 - h ^ 2) * sin φ ^ 2 by
      rw [circT_eq, circS]; ring, circT]
    ring
  have pos : 0 < 2 * √((1 - circT h φ) * (1 + circT h φ - 2 * h ^ 2)) := by rw [rt]; positivity
  refine ⟨?_, pos, ?_⟩
  · rw [rt]; exact (hasDerivAt_circT h φ).congr_deriv (by ring)
  · rw [div_mul_cancel₀ _ pos.ne']
    have dY := (hasDerivAt_Y h0 h1 (cos_pos_of_abs r1) (1/3)).comp φ
      (((hasDerivAt_id φ).const_sub (π / 2)).sub_const θ)
    refine (((hasDerivAt_circB h0 h1 c0).const_mul (2.46 + 0.46 * c)).add (dY.const_mul l)).congr_deriv ?_
    ring

/-- "each partial of the contact dot lies between zero and `.5`" -/
theorem contact_partial_range {x y : ℝ} (x0 : 1 ≤ x) (x1 : x ≤ 1.26) (y0 : 1 ≤ y) (y1 : y ≤ 1.26) :
    0 ≤ (1 - (y ^ 2 - 1) / x ^ 2) / (2 * y) ∧ (1 - (y ^ 2 - 1) / x ^ 2) / (2 * y) ≤ 0.5 := by
  have a : 0 ≤ (y ^ 2 - 1) / x ^ 2 := div_nonneg (by nlinarith) (by positivity)
  have b : (y ^ 2 - 1) / x ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]; linarith

/-- "The numerator is positive in this range." -/
theorem I3_num_pos {h X : ℝ} (hh : 0.63 ≤ h) (h1 : h ≤ 0.834) (X0 : 0.5 ≤ X) :
    0 < 2.22 * (2 / h) ^ (1 / 3 : ℝ) - 4.92 * h / (1 + X) := by
  have h0 : 0 < h := by linarith
  have a : (1.33 : ℝ) ≤ (2 / h) ^ (1 / 3 : ℝ) := by
    refine le_cbrt3 (by norm_num) ?_
    rw [le_div_iff₀ h0]; norm_num; linarith
  have b : 4.92 * h / (1 + X) ≤ 4.92 * 0.834 / 1.5 := div_le_div₀ (by norm_num) (by linarith) (by norm_num) (by linarith)
  norm_num at b; linarith

/-! ### 7.4, second derivatives -/

/-- the first derivative of `V` in `θ` -/
noncomputable def Vt (h θ : ℝ) : ℝ := 1.79 * Y1 (1/3) h θ - 2.218 * Y1 (1/3) h (insQ h - θ)
  + 0.78 * (2 * (1 - h ^ 2) * sin (2 * θ))
/-- the second derivative of `V` in `θ` -/
noncomputable def Vtt (h θ : ℝ) : ℝ := 4 * 0.78 * (1 - h ^ 2) * cos (2 * θ)
  - (1.79 * curvJ (1/3) h θ + 2.218 * curvJ (1/3) h (insQ h - θ))

/-- `V_θθ ≤ 4(.78) p cos 2θ` -/
theorem Vtt_le {h θ : ℝ} (h0 : 0.63 ≤ h) (h1 : h ≤ 0.834) (t0 : -0.4 ≤ θ) (t1 : θ ≤ 0.78) :
    HasDerivAt (insV h) (Vt h θ) θ ∧ HasDerivAt (Vt h) (Vtt h θ) θ ∧
      Vtt h θ ≤ 4 * 0.78 * (1 - h ^ 2) * cos (2 * θ) := by
  have h0' : 0 < h := by linarith
  have hh : h < 1 := by linarith
  obtain ⟨r1, r2⟩ := r_abs h0 h1 t0 t1
  have c1 := cos_pos_of_abs r2
  have c2 := cos_pos_of_abs r1
  refine ⟨?_, ?_, ?_⟩
  · have y1 := (hasDerivAt_Y h0' hh c1 (1/3)).const_mul 1.79
    have y2 := ((hasDerivAt_Y h0' hh c2 (1/3)).comp θ
      ((hasDerivAt_id θ).const_sub (insQ h))).const_mul 2.218
    have y3 := ((((hasDerivAt_sin θ).pow 2).const_mul (2 * (1 - h ^ 2))).const_add
      (2 * h ^ 2 - 1.5)).const_mul 0.78
    refine ((((y1.const_add (2.46 * arctan (√(3 - 4 * h ^ 2) / h))).add y2).sub_const
      (3.46 * Astar)).add y3).congr_deriv ?_
    unfold Vt; rw [sin_two_mul]; push_cast; ring
  · have y1 := (hasDerivAt_Y1 h0' hh c1 (1/3)).const_mul 1.79
    have y2 := ((hasDerivAt_Y1 h0' hh c2 (1/3)).comp θ
      ((hasDerivAt_id θ).const_sub (insQ h))).const_mul 2.218
    have y3 := ((hasDerivAt_sin2 θ).const_mul (2 * (1 - h ^ 2))).const_mul 0.78
    refine ((y1.sub y2).add y3).congr_deriv ?_
    unfold Vtt; ring
  · have := curv_nonneg h0 h1 t0 t1
    unfold Vtt; linarith

/-- "If `θ < 0`, `r > |θ|`. If `r < 0` then `|r| < .081` and `θ > .699`", `h < .71`, with the two bounds
`-Y''(|r|) < .193 h p`, `-Y''(θ) > .280 h p` -/
theorem r_cases {h θ : ℝ} (h0 : 0.63 ≤ h) (h1 : h ≤ 0.834) (t1 : θ ≤ 0.78) :
    (θ < 0 → |θ| < insQ h - θ) ∧ (insQ h - θ < 0 → |insQ h - θ| < 0.081 ∧ 0.699 < θ ∧ h < 0.71 ∧
      curvJ (1/3) h |insQ h - θ| ≤ 0.193 * (h * (1 - h ^ 2)) ∧
      0.280 * (h * (1 - h ^ 2)) ≤ curvJ (1/3) h θ) := by
  have q0 := q_ge h0 h1
  have h0' : 0 < h := by linarith
  have hh : h < 1 := by linarith
  have pp := pi_gt_d2
  constructor
  · intro a; rw [abs_of_neg a]; linarith
  · intro b
    have h7 := h_lt_of_q h1 (by linarith)
    have e : |insQ h - θ| = θ - insQ h := by rw [abs_of_neg b]; ring
    have hp : 0 < h * (1 - h ^ 2) := mul_pos (by linarith) (by nlinarith)
    have c1 : cubeG h (θ - insQ h) ≤ 0.193 :=
      ((cubeG_mono h0 hh (by linarith) (by linarith : θ - insQ h ≤ 0.3) (by linarith)).trans
        (curvJ_third_div_anti le_rfl h0 hh (by norm_num) (by linarith))).trans circle_table.1
    have c2 : 0.280 ≤ cubeG h θ :=
      circle_table.2.1.trans ((curvJ_third_div_anti h0 (by linarith : h ≤ 0.83) (by norm_num)
        (by norm_num) (by linarith)).trans (cubeG_mono h0 hh (by norm_num) (by linarith) (by linarith)))
    rw [e, curvJ_eq_cubeG h0' hh, curvJ_eq_cubeG h0' hh]
    exact ⟨by linarith, by linarith, h7, by nlinarith, by nlinarith⟩

/-- `f = s c - (2/3) β c²` has `df/dβ ≥ -s²` and the sign of `β` (for `β ≥ 0`; `f` is odd) -/
theorem f_deriv {β : ℝ} (b0 : |β| < π / 2) :
    ∃ d, HasDerivAt (fun β => sin β * cos β - 2 / 3 * β * cos β ^ 2) d β ∧ -sin β ^ 2 ≤ d := by
  have h := ((hasDerivAt_sin β).mul (hasDerivAt_cos β)).sub
    (((hasDerivAt_id β).const_mul (2/3)).mul ((hasDerivAt_cos β).pow 2))
  refine ⟨_, h, ?_⟩
  have c := cos_pos_of_abs b0
  have k : 0 ≤ β * sin β := by
    rcases le_total 0 β with a | a
    · exact mul_nonneg a (sin_nonneg_of_nonneg_of_le_pi a (by linarith [(abs_lt.1 b0).2, pi_pos]))
    · exact mul_nonneg_of_nonpos_of_nonpos a
        (sin_nonpos_of_nonpos_of_neg_pi_le a (by linarith [(abs_lt.1 b0).1, pi_pos]))
  have := mul_nonneg k c.le
  simp only [id]; norm_num
  nlinarith [sq_nonneg (cos β)]
theorem f_sign {β : ℝ} (b0 : 0 ≤ β) (b1 : β < π / 2) : 0 ≤ sin β * cos β - 2 / 3 * β * cos β ^ 2 := by
  have c : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith, b1⟩
  have s : β * cos β ≤ sin β := by
    rcases b0.eq_or_lt with e | e
    · simp [← e]
    · have := (lt_tan e b1).le
      rwa [tan_eq_sin_div_cos, le_div_iff₀ c] at this
  nlinarith [mul_nonneg b0 c.le]

/-- `S = h²/(1 - p s²)` with `s = sin β` -/
theorem S_sin {h x : ℝ} (h0 : 0 < h) (h1 : h < 1) (c : 0 < cos x) :
    circS h x = h ^ 2 / (1 - (1 - h ^ 2) * sin (circB h x) ^ 2) := by
  have S := circS_pos h0 h1 x
  have e : sin (circB h x) ^ 2 = 1 - h ^ 2 * cos x ^ 2 / circS h x := by
    rw [← cos_sq_B h0 c]; linarith [sin_sq_add_cos_sq (circB h x)]
  have k : 1 - (1 - h ^ 2) * sin (circB h x) ^ 2 = h ^ 2 / circS h x := by
    rw [e]; field_simp; unfold circS; rw [sin_sq]; ring
  rw [k]; field_simp

/-- `∂_x β = h/S(x)` -/
theorem beta_deriv {h x : ℝ} (h0 : 0 < h) (h1 : h < 1) (c : 0 < cos x) :
    HasDerivAt (circB h) (h / circS h x) x := hasDerivAt_circB h0 h1 c

/-- "Maximize `z (1-pz)^{2/3}` at `z = 3/(5p)`. Then `p ≥ .60` and the bound `2^{1/3} (.4/.3969)^{2/3}` suffices." -/
theorem max_num : (∀ p : ℝ, 0 < p → 3 / (5 * p) ≤ 1 → 0.60 ≤ p) ∧
    2 ^ (1/3 : ℝ) * (0.4 / 0.3969) ^ (2/3 : ℝ) < (1.28 : ℝ) := by
  constructor
  · intro p p0 h; rw [div_le_one (by positivity)] at h; linarith
  · have e : (0.4 / 0.3969 : ℝ) ^ (2/3 : ℝ) = ((0.4 / 0.3969) ^ 2) ^ (1/3 : ℝ) := by
      rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
    rw [e]; num_bound

/-- `q'` and `q''` in the printed form, `4p - 1 = 3 - 4h²` -/
theorem q_forms (h : ℝ) : Q1 h = h / ((1 - h ^ 2) * √(4 * (1 - h ^ 2) - 1)) ∧
    Q2 h = Q1 h * (1 / h + 2 * h / (1 - h ^ 2) + 4 * h / (4 * (1 - h ^ 2) - 1)) := by
  have e : 4 * (1 - h ^ 2) - 1 = 3 - 4 * h ^ 2 := by ring
  rw [e]; exact ⟨rfl, rfl⟩

/-- **The displayed bound for `V_hh`** -/
theorem Vhh_display {h θ : ℝ} (hh : 0.63 ≤ h) (hh' : h ≤ 0.834) (t0 : -0.4 ≤ θ) (t1 : θ ≤ 0.78) :
    Vhh θ h ≤ 3.12 + 4.008 * (1.26 / (3 * h ^ 2)) + 2.46 * (Q1 h / h ^ 2) + 2 * 2.218 * 1.28 * Q1 h
      + max (2.218 * (2 / h) ^ (1 / 3 : ℝ) - 2.46 / h) 0 * Q2 h + 1 := by
  have h0 : 0 < h := by linarith
  obtain ⟨r1, r2⟩ := r_abs hh hh' t0 t1
  have q10 := Q1_pos h0 (by linarith)
  have q20 := Q2_pos h0 (by linarith)
  have y1 := YhhD_le h0 (by linarith) r2
  have y2 := YhhD_le h0 (by linarith) r1
  have x1 := (YhxD_lt h0 (by linarith) hh (cos_pos_of_abs r1)).le
  have X := mul_le_mul_of_nonneg_right x1 q10.le
  have U := unit_le hh hh' t0 t1
  have Br : (2.218 * Y1 (1 / 3) h (insQ h - θ) - 2.46 / h) * Q2 h ≤
      max (2.218 * (2 / h) ^ (1 / 3 : ℝ) - 2.46 / h) 0 * Q2 h := by
    refine mul_le_mul_of_nonneg_right (le_max_of_le_left ?_) q20.le
    linarith [Y1_le hh (by linarith) r1]
  have s := sq_nonneg (sin θ)
  have e : Vhh θ h = 2.46 * (Q1 h / h ^ 2) + 1.79 * YhhD h θ + 2.218 * YhhD h (insQ h - θ)
      + 2 * 2.218 * (YhxD h (insQ h - θ) * Q1 h)
      + -(2.218 * curvJ (1 / 3) h (insQ h - θ) * Q1 h ^ 2)
      + (2.218 * Y1 (1 / 3) h (insQ h - θ) - 2.46 / h) * Q2 h + 3.12 * (1 - sin θ ^ 2) := by
    unfold Vhh; ring
  rw [e]; linarith

/-- the bracketed expression increases with `h` -/
theorem bracket_mono {h h' : ℝ} (hh : 0.63 ≤ h) (le : h ≤ h') (h1 : h' ≤ 0.834) :
    2.218 * (2 / h) ^ (1 / 3 : ℝ) - 2.46 / h ≤ 2.218 * (2 / h') ^ (1 / 3 : ℝ) - 2.46 / h' := by
  have h0 : 0 < h' := by linarith
  have w0 : 0 ≤ 2 / h' := by positivity
  have c : ((2 / h') ^ (1 / 3 : ℝ)) ^ 3 = 2 / h' := by
    rw [← rpow_natCast, ← rpow_mul w0]; norm_num
  refine (bracket_le (by linarith) le (w := (2 / h') ^ (1 / 3 : ℝ))
    (one_le_rpow (by rw [le_div_iff₀ h0]; linarith) (by norm_num)) c.le).trans (le_of_eq ?_)
  rw [c]; ring

/-- the row constants: `cos (.88) < .65`, the interpolation costs `15.32, 20.83, 34.82`, each less than the
row bounds `16, 24, 38, 49` of the two adjacent rows -/
theorem row_num : cos 0.88 < 0.65 ∧ (1000 * (0.70 - 0.63) ^ 2 * 25 / 8 ≤ (15.32 : ℝ)) ∧
    (1000 * (0.77 - 0.70) ^ 2 * 34 / 8 ≤ (20.83 : ℝ)) ∧
    (1000 * (0.834 - 0.77) ^ 2 * 68 / 8 ≤ (34.82 : ℝ)) ∧
    (15.32 : ℝ) < min 16 24 ∧ (20.83 : ℝ) < min 24 38 ∧ (34.82 : ℝ) < min 38 49 := by
  refine ⟨by num_bound, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- `K = 3120 p` for the first two spans and `.65 (3120 p)` for the last -/
theorem row_curv {h θ : ℝ} (h0 : 0.63 ≤ h) (h1 : h ≤ 0.834) (t0 : -0.4 ≤ θ) (t1 : θ ≤ 0.78) :
    1000 * Vtt h θ ≤ 3120 * (1 - h ^ 2) ∧
      (0.44 ≤ θ → 1000 * Vtt h θ ≤ 0.65 * (3120 * (1 - h ^ 2))) := by
  have V := (Vtt_le h0 h1 t0 t1).2.2
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  constructor
  · nlinarith [cos_le_one (2 * θ)]
  · intro h4
    have c : cos (2 * θ) ≤ cos 0.88 := cos_le_cos_of_nonneg_of_le_pi (by norm_num)
      (by linarith [pi_gt_three]) (by linarith)
    nlinarith [row_num.1]

end KeplerHand.Ch7B.Printed
