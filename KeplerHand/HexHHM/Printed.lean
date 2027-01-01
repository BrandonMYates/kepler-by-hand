module

public import KeplerHand.Ch8A

/-! Sections 8.3 to 8.6 of the paper: the printed numbers and formulas that are used only inside the
proofs of `HexHHM` and `Ch8C`, or in a slightly different form. Nothing depends on this file.
Here `p = 1 - h²` and `r = sin² q = .185/p`. -/

@[expose] public section

open Real Set
namespace KeplerHand.HexHHM.Printed
open KeplerHand.HexHHM KeplerHand.HexHHM.S5

/-! ### 8.3, curvature -/

/-- "`r ≥ .333` implies `p/h² ≤ 1.25`" -/
theorem p_ratio {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (r : 0.333 ≤ 0.185 / (1 - h ^ 2)) :
    (1 - h ^ 2) / h ^ 2 ≤ 1.25 := by
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  rw [le_div_iff₀ p0] at r
  rw [div_le_iff₀ (by positivity)]
  norm_num at *; linarith

/-- `k ≥ 1.30 tan φ`, `φ = π/2 - q` -/
theorem k_tan {h z x y : ℝ} (H : Caps h z x y) : 1.30 * tan (π / 2 - qq h) ≤ kk h := by
  have := H.kk_ge
  rw [tan_pi_div_two_sub, tan_eq_sin_div_cos, inv_div, mul_div_assoc', div_le_iff₀ H.sin_qq_pos]
  exact this

/-- the bound `.938 < .965` of the first column of (S7a) is the one that gives `k ≥ 1.30 tan φ` for `r < .333` -/
theorem col_938 {R T : ℝ} (hR : 0 < R) (h : 1.30 * T / (2.66 * R) ≤ 0.938) : 1.30 * T ≤ 0.965 * (2.66 * R) := by
  rw [div_le_iff₀ (by positivity)] at h; nlinarith

/-- "`p < .365/cos² (.20)`" on the short bare interval -/
theorem short_p {h x : ℝ} (x0 : 0 < x) (x1 : x < 0.20) (h1 : h < 1) (h0 : 0 < h) (hX : 0.27 < circT h x) :
    1 - h ^ 2 < 0.365 / cos 0.20 ^ 2 := by
  have hc : cos 0.20 < cos x :=
    cos_lt_cos_of_nonneg_of_le_pi x0.le (by linarith [pi_gt_three]) x1
  have k1 : (0:ℝ) < cos 0.20 := by num_bound
  have hc2 := pow_lt_pow_left₀ hc k1.le (two_ne_zero)
  have hp : 0 < 1 - h ^ 2 := by nlinarith
  rw [lt_div_iff₀ (by positivity)]
  unfold circT at hX
  nlinarith [mul_lt_mul_of_pos_left hc2 hp]

/-- the numbers for `z = -s < 0` -/
theorem negative_z : -1.01 < 1.30 * cos (2 * 0.398) - 2.511 * 1.061 * sin (2 * 0.398) ∧
    (1.21 : ℝ) < 2.44 * 0.63 * 0.922 / 0.815 ^ 2 - 2.356 * 0.389 ∧
    0.74 < 1.30 * cos (2 * 0.10) - 2.511 * 1.061 * sin (2 * 0.10) ∧
    (-0.36 : ℝ) < 2.25 * 0.63 * 0.40 - 2.356 * 0.389 ∧
    0.27 < 1.30 * cos (2 * 0.179) - 2.511 * 1.061 * sin (2 * 0.179) ∧
    0 < 2.25 * 0.63 * 0.40 - 2.356 * cos 1.372 ∧ cos (2 * 0.586) < 0.389 := by
  refine ⟨by num_bound, by norm_num, by num_bound, by norm_num, by num_bound, by num_bound, by num_bound⟩

/-- `x < .765`, `s < .179` on the active branch -/
theorem active_range {h z x y : ℝ} (H : Caps h z x y) (hT : circT h x ≤ 0.37) :
    x < 0.765 ∧ -z < 0.179 := by
  have a := H.rot.active_lt hT
  exact ⟨a, by linarith [H.pair_ge, H.qq_gt]⟩

/-- the displayed function on `[.20, .984]` -/
theorem bare_function {x : ℝ} (x0 : 0.20 ≤ x) (x1 : x ≤ 0.984) :
    0 < 1.30 + 2.44 * 0.63 / 0.815 ^ 2 * sin (2 * x) - 2.356 * cos (2 * x) := by
  have p := pi_gt_d2
  rcases le_total (2 * x) (π / 2) with h1 | h1
  · have a := sin_le_sin_of_le_of_le_pi_div_two (by linarith) h1 (by linarith : 2 * 0.20 ≤ 2 * x)
    have b := cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by linarith : 2 * 0.20 ≤ 2 * x)
    have c : 0 < 1.30 + 2.44 * 0.63 / 0.815 ^ 2 * sin (2 * 0.20) - 2.356 * cos (2 * 0.20) := by num_bound
    linarith
  · have a := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ 2 * x) (by linarith)
    have b := cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith)
    linarith

/-! ### 8.3, the short bare interval -/

/-- (R6) as printed -/
theorem R6 (Kx Jy Jz t X Y : ℝ) :
    GX Kx Jy Jz t Y X = Kx / 2 * (1 + (t + Y) / (1 + X)) - (Jz + Jy) / 2
      + (Jz - Jy) * (t - Y) / (2 * (1 - X)) + 0.589 * √(gramD t X Y) ∧
    dGX Kx Jy Jz t Y X = -(Kx * (t + Y) / (2 * (1 + X) ^ 2)) + (Jz - Jy) * (t - Y) / (2 * (1 - X) ^ 2)
      - 0.589 * ((X - t * Y) / √(gramD t X Y)) := ⟨rfl, rfl⟩

theorem short_num : -(1.22 * 0.92 / 1.53 ^ 2) + 0.55 * 0.17 / (2 * 0.47 ^ 2) + 0.589 * 0.127 / 0.5 < (0 : ℝ) ∧
    (0.772 - 0.20 : ℝ) = 0.572 := by norm_num

/-! ### 8.3, the active branch -/

/-- `h² ≤ .685` and `.305 < r < .588` -/
theorem active_box {h : ℝ} (h0 : 0.63 ≤ h) (hp : 0.315 ≤ 1 - h ^ 2) :
    h ^ 2 ≤ 0.685 ∧ 0.305 < 0.185 / (1 - h ^ 2) ∧ 0.185 / (1 - h ^ 2) < 0.588 := by
  have p0 : 0 < 1 - h ^ 2 := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · rw [lt_div_iff₀ p0]; nlinarith
  · rw [div_lt_iff₀ p0]; linarith

/-- `4(5.56) sin³(.43) cos(.43) < 2.356 cos(.86)` -/
theorem L_num : 4 * 5.56 * sin 0.43 ^ 3 * cos 0.43 < 2.356 * cos 0.86 := by num_bound

/-- `L(w) = 1.178 sin 2w - 5.56 sin⁴ w`, `0 < L' < 4.2` -/
theorem L_deriv {w : ℝ} (hw : |w| ≤ 0.43) : ∃ d, HasDerivAt (fun w => 1.178 * sin (2 * w) - 5.56 * sin w ^ 4) d w ∧
    0 < d ∧ d < 4.2 := ⟨_, hasDerivAt_Lw w, (Lw_deriv hw).1, (Lw_deriv hw).2⟩

/-- `η = β/tan β`; the bound `1 - η ≤ sin²x/(3h² + (1-3h²) sin² x) ≤ sin² x` -/
theorem eta_bound {h x : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) (x0 : 0 < x) (x1 : x < π / 2) :
    1 - circB h x / tan (circB h x) ≤ sin x ^ 2 / (3 * h ^ 2 + (1 - 3 * h ^ 2) * sin x ^ 2) ∧
    sin x ^ 2 / (3 * h ^ 2 + (1 - 3 * h ^ 2) * sin x ^ 2) ≤ sin x ^ 2 := by
  have h0 : 0 < h := by linarith
  have s0 := sin_pos_of_pos_of_lt_pi x0 (by linarith [pi_pos])
  have c0 := cos_pos_of_mem_Ioo ⟨by linarith, x1⟩
  have sc := sin_sq_add_cos_sq x
  have e : 3 * h ^ 2 + (1 - 3 * h ^ 2) * sin x ^ 2 = 3 * h ^ 2 * cos x ^ 2 + sin x ^ 2 := by
    linear_combination (3 * h ^ 2) * -sc
  have d0 : 0 < 3 * h ^ 2 * cos x ^ 2 + sin x ^ 2 := by positivity
  constructor
  · unfold circB
    rw [tan_arctan, e]
    have u0 : 0 < tan x / h := by rw [tan_eq_sin_div_cos]; positivity
    have a := arctan_ge u0.le
    have b : 3 / (3 + (tan x / h) ^ 2) ≤ arctan (tan x / h) / (tan x / h) := by
      rw [le_div_iff₀ u0]; refine le_trans (le_of_eq ?_) a; ring
    refine (sub_le_sub_left b 1).trans (le_of_eq ?_)
    rw [tan_eq_sin_div_cos]; field_simp; ring
  · rw [e, div_le_iff₀ d0]
    have : 1 ≤ 3 * h ^ 2 * cos x ^ 2 + sin x ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ 3 * h ^ 2 - 1 by nlinarith) (sq_nonneg (cos x))]
    nlinarith [sq_nonneg (sin x)]

/-- the derivative of `(2 S)^{1/3} β` divided by `2^{1/3} h^{-1/3}`, with `D₀ = p sin² x/h²` -/
theorem deriv_ratio {h x : ℝ} (h0 : 0 < h) (h1 : h < 1) (c0 : 0 < cos x) :
    HasDerivAt (fun x => (2 * circS h x) ^ (1 / 3 : ℝ) * circB h x) (Y1 (1 / 3) h x) x ∧
    Y1 (1 / 3) h x = 2 ^ (1 / 3 : ℝ) * h ^ (-(1 / 3) : ℝ) *
      ((1 + 2 * ((1 - h ^ 2) * sin x ^ 2 / h ^ 2) * (circB h x / tan (circB h x)) / 3)
        / (1 + (1 - h ^ 2) * sin x ^ 2 / h ^ 2) ^ (2 / 3 : ℝ)) := by
  refine ⟨hasDerivAt_Y h0 h1 c0 (1 / 3), ?_⟩
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have D0 : 0 < 1 + (1 - h ^ 2) * sin x ^ 2 / h ^ 2 := by positivity
  have S : circS h x = h ^ 2 * (1 + (1 - h ^ 2) * sin x ^ 2 / h ^ 2) := by
    unfold circS; field_simp
  have e1 : (2 * circS h x) ^ (1 / 3 : ℝ) = 2 ^ (1 / 3 : ℝ) * h ^ (2 / 3 : ℝ)
      * (1 + (1 - h ^ 2) * sin x ^ 2 / h ^ 2) ^ (1 / 3 : ℝ) := by
    rw [S, ← mul_assoc, mul_rpow (by positivity) D0.le, mul_rpow (by norm_num) (by positivity),
      ← rpow_natCast h 2, ← rpow_mul h0.le]; norm_num
  have e2 : (1 + (1 - h ^ 2) * sin x ^ 2 / h ^ 2) ^ (1 / 3 : ℝ) =
      (1 + (1 - h ^ 2) * sin x ^ 2 / h ^ 2) / (1 + (1 - h ^ 2) * sin x ^ 2 / h ^ 2) ^ (2 / 3 : ℝ) := by
    rw [eq_div_iff (by positivity), ← rpow_add D0]; norm_num
  have e3 : h ^ (2 / 3 : ℝ) = h ^ (-(1 / 3) : ℝ) * h := by
    rw [← rpow_add_one h0.ne']; norm_num
  have e4 : (1 - h ^ 2) * sin (2 * x) * circB h x =
      2 * h * (((1 - h ^ 2) * sin x ^ 2 / h ^ 2) * (circB h x / tan (circB h x))) := by
    unfold circB; rw [tan_arctan]
    by_cases s : sin x = 0
    · rw [tan_eq_sin_div_cos, s]; simp
    · rw [tan_eq_sin_div_cos, sin_two_mul]; field_simp
  unfold Y1
  rw [show (1 / 3 : ℝ) * ((1 - h ^ 2) * sin (2 * x)) * circB h x
    = 1 / 3 * ((1 - h ^ 2) * sin (2 * x) * circB h x) by ring, e4, e1, S, e3, e2]
  field_simp
  ring

/-- `2.25 2^{1/3} (.63)^{-7/3} (2/3) < 5.56` -/
theorem const_556 : 2.25 * 2 ^ (1 / 3 : ℝ) * 0.63 ^ (-(7 / 3) : ℝ) * (2 / 3) < (5.56 : ℝ) := by
  have e : (0.63 : ℝ) ^ (-(7 / 3) : ℝ) = ((1 / 0.63) ^ 7) ^ (1 / 3 : ℝ) := by
    rw [one_div, inv_pow, inv_rpow (by positivity), ← rpow_natCast, ← rpow_mul (by norm_num),
      ← rpow_neg (by norm_num)]
    norm_num
  rw [e]; num_bound

/-- for `z > φ - .03`: `.63 - 2p(.03) > .592`, `z > .66`, `sin 2z > .92`, and the drop is above `.45 p` -/
theorem high_z {h z x y K : ℝ} (H : Caps h z x y) (hp : 0.315 ≤ 1 - h ^ 2) (hz : π / 2 - qq h - 0.03 < z)
    (hK : 2.92 ≤ K) : 0.592 < 0.63 - 2 * (1 - h ^ 2) * 0.03 ∧ 0.66 < z ∧ 0.92 < sin (2 * z) ∧
    0.45 * (1 - h ^ 2) < (1 - h ^ 2) * K * sin (2 * z) * circB h z / (4 * circS h z) := by
  have q := H.qq_le hp
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  have p0 := H.p_pos
  have z1 : 0.66 < z := by linarith
  have z2 := (le_abs_self z).trans H.abs_le_phi
  have φ := H.phi_lt
  have s : 0.92 < sin (2 * z) := by
    have n1 : (0.92 : ℝ) < sin 1.32 := by num_bound
    have n2 : (0.92 : ℝ) < sin 1.97 := by num_bound
    rcases le_total (2 * z) (π / 2) with g | g
    · exact n1.trans_le (sin_le_sin_of_le_of_le_pi_div_two (by linarith) g (by linarith))
    · rw [← sin_pi_sub (2 * z)]; rw [← sin_pi_sub 1.97] at n2
      exact n2.trans_le (sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith))
  refine ⟨by linarith [H.p_le], z1, s, ?_⟩
  have b := circB_ge H.h0 H.h1 (by linarith) H.lt_half
  have S0 := H.S_pos
  have S1 := H.S_le
  rw [lt_div_iff₀ (by linarith)]
  have a1 : 0.92 * 0.66 ≤ sin (2 * z) * circB h z := mul_le_mul s.le (by linarith) (by norm_num) (by linarith)
  have a2 : 2.92 * (0.92 * 0.66) ≤ K * (sin (2 * z) * circB h z) := mul_le_mul hK a1 (by norm_num) (by linarith)
  have a3 : 0.45 * (4 * circS h z) < K * (sin (2 * z) * circB h z) := by linarith
  have := mul_lt_mul_of_pos_left a3 p0
  linarith

/-- the displacement `.03` changes `L(q - z)` by less than `.126` -/
theorem L_change {v w : ℝ} (hv : -0.43 ≤ v) (hw : w ≤ 0.43) (h1 : v ≤ w) (h2 : w - v ≤ 0.03) :
    |Lw w - Lw v| ≤ 0.126 := by
  obtain ⟨a, b⟩ := Lw_diff hv h1 hw
  rw [abs_of_nonneg (by linarith)]; linarith

/-- the net coefficient `.65 - 1.178 cos 2q > 0` -/
theorem net_coeff {r : ℝ} (hr : r ∈ Ir) : 0 < 0.65 - 1.178 * (1 - 2 * r) := by linarith [hr.1]

/-- `k` is positive and decreasing, and `k'/k = -1.25 (.185)/(r² h²)`, `h² = 1 - .185/r` -/
theorem k_log {r : ℝ} (hr : r ∈ Ir) : 0 < k0 r ∧ k0' r / k0 r = -1.25 * 0.185 / (r ^ 2 * wr r) := by
  have k := k0_pos hr
  obtain ⟨r0, w0, -⟩ := wr_bounds hr
  have w0 : 0 < wr r := by linarith
  refine ⟨k, ?_⟩
  rw [div_eq_iff k.ne']
  unfold k0 k0'
  rw [show (-(9 / 4) : ℝ) = -(5 / 4) - 1 by norm_num, rpow_sub_one w0.ne']
  field_simp; ring

/-- the second derivative of `r f(.185/r)` is `(.185)² f''(.185/r)/r³` -/
theorem second_deriv {f f' f'' : ℝ → ℝ} {r : ℝ} (r0 : 0 < r) (h1 : ∀ u, 0 < u → HasDerivAt f (f' u) u)
    (h2 : HasDerivAt f' (f'' (0.185 / r)) (0.185 / r)) : ∃ g : ℝ → ℝ,
    (∀ r, 0 < r → HasDerivAt (fun r => r * f (0.185 / r)) (g r) r) ∧
      HasDerivAt g (0.185 ^ 2 * f'' (0.185 / r) / r ^ 3) r := by
  have d (r : ℝ) (r0 : 0 < r) : HasDerivAt (fun r : ℝ => 0.185 / r) (-0.185 / r ^ 2) r :=
    ((hasDerivAt_const r (0.185 : ℝ)).div (hasDerivAt_id r) r0.ne').congr_deriv (by simp)
  refine ⟨fun r => f (0.185 / r) - 0.185 / r * f' (0.185 / r), fun r r0 => ?_, ?_⟩
  · refine ((hasDerivAt_id r).mul ((h1 (0.185 / r) (by positivity)).comp r (d r r0))).congr_deriv ?_
    simp only [id, Function.comp]; field_simp; ring
  · refine (((h1 (0.185 / r) (by positivity)).comp r (d r r0)).sub
      ((d r r0).mul (h2.comp r (d r r0)))).congr_deriv ?_
    simp only [Function.comp]; field_simp; ring

/-- at `z = φ - .03`, with `d = 2r - 1 = -cos 2q`, `s = sin 2q` -/
theorem end_angles (q : ℝ) :
    cos (2 * (π / 2 - q - 0.03)) = -cos (2 * q) * cos 0.06 + sin (2 * q) * sin 0.06 ∧
    sin (2 * (q - (π / 2 - q - 0.03))) =
      2 * -cos (2 * q) * sin (2 * q) * cos 0.06 + (1 - 2 * (-cos (2 * q)) ^ 2) * sin 0.06 ∧
    cos (2 * (q - (π / 2 - q - 0.03))) =
      (1 - 2 * (-cos (2 * q)) ^ 2) * cos 0.06 - 2 * -cos (2 * q) * sin (2 * q) * sin 0.06 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show 2 * (π / 2 - q - 0.03) = π - (2 * q + 0.06) by ring, cos_pi_sub, cos_add]; ring
  · rw [show 2 * (q - (π / 2 - q - 0.03)) = (2 * (2 * q) + 0.06) - π by ring, sin_sub_pi, sin_add,
      sin_two_mul (2 * q), cos_two_mul (2 * q)]; ring
  · rw [show 2 * (q - (π / 2 - q - 0.03)) = (2 * (2 * q) + 0.06) - π by ring, cos_sub_pi, cos_add,
      sin_two_mul (2 * q), cos_two_mul (2 * q)]; ring

/-- `|d| ≤ .39`, `s > .92`, `4(1.178)(2.71) < 13` -/
theorem d_s {r : ℝ} (hr : r ∈ Ir) : |2 * r - 1| ≤ 0.39 ∧ 0.92 < √(1 - (2 * r - 1) ^ 2) ∧
    (4 * 1.178 * 2.71 : ℝ) < 13 := by
  refine ⟨abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_, by norm_num⟩
  have := sr_gt hr
  rwa [← sr_sq hr, sqrt_sq (by linarith)]

/-- "Even with the rounding errors, both endpoints of every resulting affine bound are positive." -/
theorem table_ends :
    (0 : ℝ) < (0.244 - 0.001) - (0.294 + 0.001) * (0.588 - 0.54) + (-0.221 - 0.001) ∧
    (0 : ℝ) < (0.244 - 0.001) + (0.294 - 0.001) * (0.54 - 0.305) + (-0.303 - 0.001) ∧
    (0 : ℝ) < (1.343 - 0.001) + (8.444 - 0.001) * (0.333 - 0.305) + (-1.404 - 0.001) - 13 * (0.333 - 0.305) ^ 2 / 8 ∧
    (0 : ℝ) < (1.343 - 0.001) + (-1.242 - 0.001) - 13 * (0.333 - 0.305) ^ 2 / 8 ∧
    (0 : ℝ) < (0.980 - 0.001) + (4.372 - 0.001) * (0.40 - 0.333) + (-1.242 - 0.001) - 13 * (0.40 - 0.333) ^ 2 / 8 ∧
    (0 : ℝ) < (0.980 - 0.001) + (-0.947 - 0.001) - 13 * (0.40 - 0.333) ^ 2 / 8 ∧
    (0 : ℝ) < (0.863 - 0.001) + (3.503 - 0.001) * (0.43 - 0.40) + (-0.947 - 0.001) - 13 * (0.47 - 0.40) ^ 2 / 8 ∧
    (0 : ℝ) < (0.863 - 0.001) - (3.503 + 0.001) * (0.47 - 0.43) + (-0.700 - 0.001) - 13 * (0.47 - 0.40) ^ 2 / 8 ∧
    (0 : ℝ) < (0.739 - 0.001) + (-0.700 - 0.001) - 13 * (0.588 - 0.47) ^ 2 / 8 ∧
    (0 : ℝ) < (0.739 - 0.001) - (2.756 + 0.001) * (0.588 - 0.47) + (-0.359 - 0.001) - 13 * (0.588 - 0.47) ^ 2 / 8 := by
  norm_num

/-! ### 8.4 -/

/-- `e = (1-t)/2 ∈ [.185, .25]`; the ratio of the sums is `cot Q₀` -/
theorem e_range {t : ℝ} (t0 : 0.5 ≤ t) (t1 : t ≤ 0.63) : (1 - t) / 2 ∈ Icc (0.185 : ℝ) 0.25 :=
  ⟨by linarith, by linarith⟩
theorem cot_ratio (x y : ℝ) : (cos (2 * x) + cos (2 * y)) * sin (x + y) =
    (sin (2 * x) + sin (2 * y)) * cos (x + y) := by
  have e1 : 2 * x = (x + y) + (x - y) := by ring
  have e2 : 2 * y = (x + y) - (x - y) := by ring
  rw [e1, e2]
  generalize x + y = P; generalize x - y = D
  rw [cos_add, cos_sub, sin_add, sin_sub]; ring

/-- "Equivalently": `m = h² + e`, `e = p sin² Q₀` -/
theorem two_bare_equiv {h Q : ℝ} (h0 : 0 < h) (h1 : h < 1) (Q0 : 0 < Q) (Q1 : Q < π / 2) :
    2.356 * (cos Q / sin Q) < 2.44 * h / (h ^ 2 + (1 - h ^ 2) * sin Q ^ 2) ^ 2 ↔
    2.356 ^ 2 * (1 - (h ^ 2 + (1 - h ^ 2) * sin Q ^ 2)) * (h ^ 2 + (1 - h ^ 2) * sin Q ^ 2) ^ 4 <
      2.44 ^ 2 * ((h ^ 2 + (1 - h ^ 2) * sin Q ^ 2) - (1 - h ^ 2) * sin Q ^ 2) * ((1 - h ^ 2) * sin Q ^ 2) := by
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have s := sin_pos_of_pos_of_lt_pi Q0 (by linarith [pi_pos])
  have c := cos_pos_of_mem_Ioo ⟨by linarith, Q1⟩
  have sc := sin_sq_add_cos_sq Q
  set m := h ^ 2 + (1 - h ^ 2) * sin Q ^ 2 with hm
  have m0 : 0 < m := by positivity
  rw [mul_div_assoc', div_lt_div_iff₀ s (by positivity),
    ← pow_lt_pow_iff_left₀ (n := 2) (by positivity) (by positivity) two_ne_zero]
  have e : 1 - m = (1 - h ^ 2) * cos Q ^ 2 := by rw [hm]; linear_combination (h ^ 2 - 1) * sc
  rw [e, show m - (1 - h ^ 2) * sin Q ^ 2 = h ^ 2 by rw [hm]; ring, ← mul_lt_mul_iff_right₀ p0]
  constructor <;> intro g <;> linarith

/-- `(1-m) m⁴` increases up to `m = .8` -/
theorem quartic_mono : MonotoneOn (fun m : ℝ => (1 - m) * m ^ 4) (Icc 0 0.8) := by
  have d (m : ℝ) : HasDerivAt (fun m : ℝ => (1 - m) * m ^ 4) (m ^ 3 * (4 - 5 * m)) m :=
    (((hasDerivAt_id m).const_sub 1).mul (hasDerivAt_pow 4 m)).congr_deriv (by simp only [id]; norm_num; ring)
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun m _ => (d m).continuousAt.continuousWithinAt)
    (fun m _ => (d m).differentiableAt.differentiableWithinAt) (fun m hm => ?_)
  rw [interior_Icc] at hm
  rw [(d m).deriv]
  exact mul_nonneg (pow_nonneg hm.1.le 3) (by linarith [hm.2])
/-- the two substitutions: `.5819`, `.61` for `m ≤ .61` and `.61`, `.8` for `m ≥ .61` -/
theorem two_bare_subst {m : ℝ} (m0 : 0.5819 ≤ m) (m1 : m < 1) :
    (m ≤ 0.61 → (1 - m) * m ^ 4 ≤ (1 - 0.61) * 0.61 ^ 4) ∧ (1 - m) * m ^ 4 ≤ (1 - 0.8) * 0.8 ^ 4 ∧
    (2.356 ^ 2 * ((1 - 0.61) * 0.61 ^ 4) < (2.44 : ℝ) ^ 2 * (0.185 * (0.5819 - 0.185))) ∧
    (2.356 ^ 2 * ((1 - 0.8) * 0.8 ^ 4) < (2.44 : ℝ) ^ 2 * (0.185 * (0.61 - 0.185))) := by
  refine ⟨fun h => ?_, ?_, by norm_num, by norm_num⟩
  · exact quartic_mono ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ h
  · have : (1 - 0.8) * 0.8 ^ 4 - (1 - m) * m ^ 4 = (m - 0.8) ^ 2 * (m ^ 3 + 0.6 * m ^ 2 + 0.32 * m + 0.128) := by ring
    have : 0 ≤ (m - 0.8) ^ 2 * (m ^ 3 + 0.6 * m ^ 2 + 0.32 * m + 0.128) := by positivity
    linarith

/-- "Here `1 - p cos² x > .635` gives `h > .63`" -/
theorem small_x_height {h x : ℝ} (h0 : 0 < h) (h1 : h < 1) (x0 : 0 ≤ x) (x1 : x < 0.58)
    (X : 0.27 < circT h x) : 0.635 < 1 - (1 - h ^ 2) * cos x ^ 2 ∧ 0.63 < h := by
  have a : 0.635 < 1 - (1 - h ^ 2) * cos x ^ 2 := by unfold circT at X; linarith
  refine ⟨a, ?_⟩
  have n : (0.836 : ℝ) < cos 0.58 := by num_bound
  have c := n.trans_le (cos_le_cos_of_nonneg_of_le_pi x0 (by linarith [pi_gt_three]) x1.le)
  have c2 : 0.836 ^ 2 < cos x ^ 2 := pow_lt_pow_left₀ c (by norm_num) two_ne_zero
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  nlinarith

/-- `1 - Y ≤ (1-X)/cos² x ≤ 1.43 (1-X)` and `-.044 < Y` -/
theorem Y0_bound {h x y : ℝ} (h0 : 0 < h) (h1 : h < 1) (x0 : 0 ≤ x) (x1 : x < 0.58)
    (X : 0.27 < circT h x) : 1 - 1.43 * (1 - circT h x) ≤ circT h y ∧ -0.044 < circT h y := by
  have n : (0.6995 : ℝ) < cos 0.58 ^ 2 := by num_bound
  have n' : (0 : ℝ) < cos 0.58 := by num_bound
  have c := cos_le_cos_of_nonneg_of_le_pi x0 (by linarith [pi_gt_three]) x1.le
  have c2 := n.trans_le (pow_le_pow_left₀ n'.le c 2)
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have a : 1 - 1.43 * (1 - circT h x) ≤ circT h y := by
    unfold circT
    have := mul_le_mul_of_nonneg_left (cos_sq_le_one y) p0.le
    nlinarith [mul_lt_mul_of_pos_left c2 p0]
  exact ⟨a, by linarith⟩

/-- the constants of the bound for `∂_X G_X`: `F ≤ √(1-t²) < .867`, `.679`, `.748`, and
`X - tY ≥ X - .63Y - .006 > 0` -/
theorem bd_constants {t X Y : ℝ} (t0 : 0.5 ≤ t) (t1 : t ≤ 0.63) (X0 : 0.27 ≤ X) (Y0 : -0.044 ≤ Y) (Y1 : Y ≤ 0.37) :
    √(gramD t X Y) ≤ √(1 - t ^ 2) ∧ √(1 - t ^ 2) < 0.867 ∧ (0.679 : ℝ) < 0.589 / 0.867 ∧
    (2.988 - 2.24 : ℝ) = 0.748 ∧ X - 0.63 * Y - 0.006 ≤ X - t * Y ∧ 0 < X - 0.63 * Y - 0.006 ∧
    (0.679 * 0.63 : ℝ) < 1.22 / 1.63 ^ 2 := by
  refine ⟨?_, ?_, by norm_num, by norm_num, by nlinarith, by linarith, by norm_num⟩
  · refine Real.sqrt_le_sqrt ?_
    unfold gramD
    nlinarith [sq_nonneg (X - t * Y), mul_nonneg (sq_nonneg Y) (show 0 ≤ 1 - t ^ 2 by nlinarith)]
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith

/-- "The coefficients in powers of `X - .27` exceed `.044, .712, -1.496, 1.033, -.394, .067`" -/
theorem quintic : ∃ c₀ c₁ c₂ c₃ c₄ c₅ : ℝ, 0.044 < c₀ ∧ 0.712 < c₁ ∧ -1.496 < c₂ ∧ 1.033 < c₃ ∧
    -0.394 < c₄ ∧ 0.067 < c₅ ∧ ∀ X : ℝ, 1 - X ≠ 0 → 1 + X ≠ 0 →
      -Hex.r6bd X (1 - 1.43 * (1 - X)) * (1 - X ^ 2) ^ 2 = c₀ + c₁ * (X - 0.27) + c₂ * (X - 0.27) ^ 2
        + c₃ * (X - 0.27) ^ 3 + c₄ * (X - 0.27) ^ 4 + c₅ * (X - 0.27) ^ 5 := by
  refine ⟨4472108757390923/100000000000000000, 142582488942489/200000000000000, -1495292008773/1000000000000,
    10336848761/10000000000, -78777077/200000000, 672889/10000000, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, fun X h1 h2 => ?_⟩
  unfold Hex.r6bd
  rw [show 1 - X ^ 2 = (1 - X) * (1 + X) by ring]
  field_simp; ring

/-- the derivative of `R(x,h) = 2.44 h v (1+v²)²/(h²+v²)²` in `v = tan x` and in `h` -/
theorem R_derivs {h v : ℝ} (h0 : 0 < h) :
    HasDerivAt (fun v => Hex.Rf h v)
      (2.44 * h * (1 + v ^ 2) * (h ^ 2 + (5 * h ^ 2 - 3) * v ^ 2 + v ^ 4) / (h ^ 2 + v ^ 2) ^ 3) v ∧
    HasDerivAt (fun h => Hex.Rf h v)
      (2.44 * v * (1 + v ^ 2) ^ 2 * (v ^ 2 - 3 * h ^ 2) / (h ^ 2 + v ^ 2) ^ 3) h := by
  have n : h ^ 2 + v ^ 2 ≠ 0 := by positivity
  have sv : HasDerivAt (fun v : ℝ => v ^ 2) (2 * v) v := by simpa using hasDerivAt_pow 2 v
  have sh : HasDerivAt (fun h : ℝ => h ^ 2) (2 * h) h := by simpa using hasDerivAt_pow 2 h
  constructor
  · have := ((((hasDerivAt_id v).const_mul (2.44 * h)).mul ((sv.const_add 1).pow 2)).div
      ((sv.const_add (h ^ 2)).pow 2) (pow_ne_zero 2 n))
    unfold Hex.Rf
    refine this.congr_deriv ?_
    simp only [id]; norm_num; field_simp; ring
  · have := ((((hasDerivAt_id h).const_mul 2.44).mul_const (v * (1 + v ^ 2) ^ 2)).div
      ((sh.add_const (v ^ 2)).pow 2) (pow_ne_zero 2 n))
    unfold Hex.Rf
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun h => ?_)
    · simp only [id]; norm_num; field_simp; ring
    · simp only [id, Pi.div_apply, Pi.pow_apply]; ring
theorem R_sign {h v : ℝ} (hh : 0.63 ≤ h) : 0 < h ^ 2 + (5 * h ^ 2 - 3) * v ^ 2 + v ^ 4 := by
  have h2 : 0.3969 ≤ h ^ 2 := by nlinarith
  nlinarith [sq_nonneg (v ^ 2 - 0.5078), sq_nonneg v, mul_nonneg (sub_nonneg.2 h2) (sq_nonneg v)]

/-- the columns `R >` and `|J(y)|/h <` of the table, with strict inequalities; `J` is `curvJ (1/3)/p` -/
theorem R8_table_R {h x : ℝ} (hh : 0.63 ≤ h) (x1 : x < π / 2) :
    (h ≤ 0.75 → 0.586 ≤ x → 2.50 < Hex.Rf h (tan x)) ∧
    (0.75 ≤ h → h ≤ 0.795 → 0.707 ≤ x → 2.65 < Hex.Rf h (tan x)) ∧
    (h ≤ 0.795 → 0.726 ≤ x → 2.72 < Hex.Rf h (tan x)) ∧
    (h ≤ 0.70 → 0.866 ≤ x → 3.23 < Hex.Rf h (tan x)) := by
  refine ⟨fun h2 hx => ?_, fun h1 h2 hx => ?_, fun h2 hx => ?_, fun h2 hx => ?_⟩
  · exact lt_of_lt_of_le (by norm_num : (2.50 : ℝ) < 2.501) (Hex.Rf_ge le_rfl hh h2 (v := 0.6637) (by norm_num)
      (Hex.tan_ge (by num_bound) (by norm_num) hx x1) (by norm_num) (by num_bound) (by num_bound))
  · exact lt_of_lt_of_le (by norm_num : (2.65 : ℝ) < 2.651) (Hex.Rf_ge (by norm_num) h1 h2 (v := 0.8543) (by norm_num)
      (Hex.tan_ge (by num_bound) (by norm_num) hx x1) (by norm_num) (by num_bound) (by num_bound))
  · exact lt_of_lt_of_le (by norm_num : (2.72 : ℝ) < 2.721) (Hex.Rf_ge le_rfl hh h2 (v := 0.8877) (by norm_num)
      (Hex.tan_ge (by num_bound) (by norm_num) hx x1) (by norm_num) (by num_bound) (by num_bound))
  · exact lt_of_lt_of_le (by norm_num : (3.23 : ℝ) < 3.231) (Hex.Rf_ge le_rfl hh h2 (v := 1.1757) (by norm_num)
      (Hex.tan_ge (by num_bound) (by norm_num) hx x1) (by norm_num) (by num_bound) (by num_bound))
theorem R8_table_J {h s : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) (s0 : 0 ≤ s) :
    (s ≤ 0.14 → curvJ (1/3) h s < 0.025 * (h * (1 - h ^ 2))) ∧
    (s ≤ 0.28 → curvJ (1/3) h s < 0.161 * (h * (1 - h ^ 2))) ∧
    (s ≤ 0.398 → curvJ (1/3) h s < 0.375 * (h * (1 - h ^ 2))) := by
  have p : 0 < h * (1 - h ^ 2) := mul_pos (by linarith) (by nlinarith)
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · exact (Hex.J_le_of hh h1 s0 k (by norm_num) (c := 0.02499) (by num_bound)).trans_lt (by nlinarith)
  · exact (Hex.J_le_of hh h1 s0 k (by norm_num) (c := 0.16099) (by num_bound)).trans_lt (by nlinarith)
  · exact (Hex.J_le_of hh h1 s0 k (by norm_num) (c := 0.37499) (by num_bound)).trans_lt (by nlinarith)

/-- "All four comparisons are positive." -/
theorem R8_comparisons : (0.613 : ℝ) < 0.37 / 0.6031 ∧
    (0 : ℝ) < 0.613 * (2.50 - 2.356) - 2.367 * 0.75 * 0.025 ∧
    (0 : ℝ) < 0.613 * (2.65 - 2.356) - 2.367 * 0.795 * 0.025 ∧
    0 < 0.613 * (2.72 - 2.356) + 4.712 * sin 0.14 ^ 2 - 2.367 * 0.795 * 0.161 ∧
    0 < 0.613 * (3.23 - 2.356) + 4.712 * sin 0.28 ^ 2 - 2.367 * 0.70 * 0.375 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by num_bound, by num_bound⟩

/-- the three values of `R` for `y > 0` -/
theorem R_values : 3 < Hex.Rf 0.63 (tan 0.58) ∧ 2.36 < Hex.Rf 0.78 (tan 0.58) ∧
    2.36 < Hex.Rf 0.869 (tan 0.68) := by
  unfold Hex.Rf; refine ⟨by num_bound, by num_bound, by num_bound⟩

/-- in the strip `Y ≥ max(.216, 1 - 1.66(1-X))` -/
theorem strip_Y {h x y : ℝ} (h0 : 0.78 ≤ h) (h1 : h < 1) (x0 : 0 ≤ x) (x1 : x ≤ 0.68) :
    max 0.216 (1 - 1.66 * (1 - circT h x)) ≤ circT h y := by
  have n : (0.6025 : ℝ) < cos 0.68 ^ 2 := by num_bound
  have n' : (0 : ℝ) < cos 0.68 := by num_bound
  have c := cos_le_cos_of_nonneg_of_le_pi x0 (by linarith [pi_gt_three]) x1
  have c2 := n.trans_le (pow_le_pow_left₀ n'.le c 2)
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have k := mul_le_mul_of_nonneg_left (cos_sq_le_one y) p0.le
  refine max_le ?_ ?_ <;> unfold circT
  · nlinarith
  · nlinarith [mul_lt_mul_of_pos_left c2 p0]

/-- the bound of the positive term: `.57` at `X = .525, Y = .216`, and in `w = 1/(1-X)` above `.525` -/
theorem positive_term : (0.748 - 0.65 * 0.216) * (0.63 - 0.216) / (2 * (1 - 0.525) ^ 2) < (0.57 : ℝ) ∧
    (∀ X : ℝ, X < 1 → (0.748 - 0.65 * (1 - 1.66 * (1 - X))) * (0.63 - (1 - 1.66 * (1 - X))) / (2 * (1 - X) ^ 2) =
      (0.098 * (1 / (1 - X)) + 1.079) * (1.66 - 0.37 * (1 / (1 - X))) / 2) ∧
    AntitoneOn (fun w : ℝ => (0.098 * w + 1.079) * (1.66 - 0.37 * w) / 2) (Ici 0) ∧
    (0.098 * (1 / (1 - 0.525)) + 1.079) * (1.66 - 0.37 * (1 / (1 - 0.525))) / 2 < (0.57 : ℝ) := by
  refine ⟨by norm_num, fun X h => ?_, fun u hu v hv h => ?_, by norm_num⟩
  · have : 1 - X ≠ 0 := by linarith
    field_simp; ring
  · have hu : 0 ≤ u := hu
    have hv : 0 ≤ v := hv
    simp only
    nlinarith [mul_nonneg (sub_nonneg.2 h) (add_nonneg hu hv)]

/-- "The two other terms sum to at most ... `< -.61`" -/
theorem other_terms {X : ℝ} (X0 : 0 ≤ X) (X1 : X ≤ 0.63) :
    -(1.22 * 0.716 / (1 + X) ^ 2) - 0.679 * (X - 0.63 * 0.216 - 0.006) < -0.61 := by
  have a2 : (3 * 1.37 - 2 * (1 + X)) / 1.37 ^ 3 ≤ 1 / (1 + X) ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (1 + X) + 1.37) (sq_nonneg (X - 0.37))]
  have e : 1.22 * 0.716 / (1 + X) ^ 2 = 1.22 * 0.716 * (1 / (1 + X) ^ 2) := by ring
  rw [e]; norm_num at a2 ⊢; linarith

/-! ### 8.5 -/

/-- the switch of the `HH` contact, `K = 2.92 + .52 y`, is below the contact dot -/
theorem HH_switch {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 0.13) :
    ((2.92 + 0.52 * y) / 2.66) ^ 4 - 1 ≤ 0.4522 + 1.072 * y ∧ 0.4522 + 1.072 * y < 0.5 + y - 1.5 * y ^ 2 := by
  constructor
  · -- convexity in `y`: a chord
    obtain ⟨s, rfl⟩ : ∃ s, y = 0.13 * s := ⟨y / 0.13, by field_simp⟩
    have s0 : 0 ≤ s := by linarith
    have s1 : s ≤ 1 := by linarith
    have c := (convexOn_pow 4).2 (x := (2.92 : ℝ) / 2.66) (by simp; norm_num) (y := (2.9876 : ℝ) / 2.66)
      (by simp; norm_num) (sub_nonneg.2 s1) s0 (by ring)
    simp only [smul_eq_mul] at c
    have e : (1 - s) * (2.92 / 2.66) + s * (2.9876 / 2.66) = (2.92 + 0.52 * (0.13 * s)) / 2.66 := by ring
    rw [e] at c
    have n1 : ((2.92 : ℝ) / 2.66) ^ 4 ≤ 1.4522 := by norm_num
    have n2 : ((2.9876 : ℝ) / 2.66) ^ 4 ≤ 1.59156 := by norm_num
    have m1 := mul_le_mul_of_nonneg_left n1 (sub_nonneg.2 s1)
    have m2 := mul_le_mul_of_nonneg_left n2 s0
    linarith
  · nlinarith
theorem contact_ge {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : b + c ≤ 0.26) :
    0.5 + (b + c) / 2 - 1.5 * ((b + c) / 2) ^ 2 ≤ contact (1 + b) (1 + c) := by
  have := (contactBounds b c hb (by linarith) hc (by linarith)).1
  nlinarith [sq_nonneg (b - c)]

/-- `X ≥ 1 - p - √(p(p - .185)) > -.106` -/
theorem X_end {p : ℝ} (p0 : 0.185 ≤ p) (p1 : p ≤ 0.6031) : -0.106 < 1 - p - √(p * (p - 0.185)) := by
  have : √(p * (p - 0.185)) < 0.5023 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  linarith

/-- the claims before the worst lifts -/
theorem multipliers {t X Y : ℝ} (h : Dom t X Y) :
    -0.165 < gg t X Y ∧ ll t X Y / (1 + X) < 0.787 ∧ ll t X Y / Fd t X Y < 1.89 ∧ ll t X Y / 2 ≤ Vd t X Y ∧
    0.73 * (1 + X) ^ (1 / 3 : ℝ) ≤ (1 + X) ^ (1 / 3 : ℝ) * (1 - (ll t X Y / 2 - Vd t X Y / 3) / (1 + X)) ∧
    0 < (1 + Y) ^ (1 / 3 : ℝ) * (1 - gg t X Y) ∧
    (1 + Y) ^ (1 / 3 : ℝ) * (1 - gg t X Y) ≤ 1.165 * (1 + X) ^ (1 / 3 : ℝ) ∧
    0 < 0.45 * ((1 + X) ^ (1 / 3 : ℝ) * (1 - (ll t X Y / 2 - Vd t X Y / 3) / (1 + X)))
      - 0.20 * ((1 + Y) ^ (1 / 3 : ℝ) * (1 - gg t X Y)) + 0.26 * gg t X Y ∧
    -(0.25 * ((1 + Y) ^ (1 / 3 : ℝ) * (1 - gg t X Y))) - 0.26 * gg t X Y < 0 := by
  obtain ⟨g1, g2⟩ := gg_bounds h
  have hF := h.F
  have x0 : 0 < 1 + X := by linarith [h.hX]
  have y0 : 0 < 1 + Y := by linarith [h.hY]
  obtain ⟨A0, A3⟩ := cube_rt x0
  obtain ⟨B0, B3⟩ := cube_rt y0
  have BA : (1 + Y) ^ (1 / 3 : ℝ) ≤ (1 + X) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow y0.le (by linarith [h.hYX]) (by norm_num)
  have A1 : 0.96 ≤ (1 + X) ^ (1 / 3 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) A0.le ?_
    rw [A3]; norm_num; linarith [h.hX]
  have B1 : 0.9 ≤ (1 + Y) ^ (1 / 3 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) B0.le ?_
    rw [B3]; norm_num; linarith [h.hY]
  have l0 : 0 < ll t X Y := by unfold ll; linarith [h.ht', h.hYX]
  have l1 : ll t X Y < 0.787 * (1 + X) := by unfold ll; linarith [h.ht, h.hY, h.hX']
  have l2 : ll t X Y / Fd t X Y < 1.89 := by
    rw [div_lt_iff₀ (by linarith)]; unfold ll; linarith [h.ht, h.hY, h.hX']
  have V1 : ll t X Y / 2 ≤ Vd t X Y := by
    have := arctan_ge_half (div_nonneg l0.le (by linarith)) l2.le
    unfold Vd
    have k := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ Fd t X Y)
    refine le_trans (le_of_eq ?_) k
    field_simp
  have P1 : 0.73 ≤ 1 - (ll t X Y / 2 - Vd t X Y / 3) / (1 + X) := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ x0]; linarith
  refine ⟨g1, by rwa [div_lt_iff₀ x0], l2, V1, ?_⟩
  generalize (1 + X) ^ (1 / 3 : ℝ) = A at *
  generalize (1 + Y) ^ (1 / 3 : ℝ) = B at *
  generalize gg t X Y = g at *
  generalize 1 - (ll t X Y / 2 - Vd t X Y / 3) / (1 + X) = p at *
  have P : 0.73 * A ≤ A * p := by nlinarith
  have Q0 : 0 < B * (1 - g) := mul_pos B0 g2
  have Q1 : B * (1 - g) ≤ 1.165 * A := by nlinarith
  refine ⟨P, Q0, Q1, by nlinarith, ?_⟩
  rcases le_total 0 g with h | h
  · nlinarith
  · nlinarith

/-- `2.988(.577-.37)(.014) < .009`, and `λ_x, λ_y, K` at the worst lifts -/
theorem last_009 : (2.988 * (0.577 - 0.37) * 0.014 : ℝ) < 0.009 ∧ lamHM 0 0 = 2.25 ∧
    lamHM 0.26 0 = 2.315 ∧ KHH 0 0.26 = 2.9876 := by unfold lamHM KHH; norm_num

/-- the printed cubic -/
theorem cubic_form (t X Y F V Dl Du : ℝ) : cub t X Y F V Dl Du =
    2.25 * (1 - X) * (2 + 2 * X - ((1 - t) + (X - Y)) + 2 * V / 3)
    - 2.315 * (2 * (1 - X ^ 2) - (1 + X) * (1 - t)
        - (X - Y) * ((2 * (1 - X) - (1 - t)) / 3 - (1 + X)))
    + 1.178 * (1 - X) * F * Dl - 2.9876 * ((1 - t) - (X - Y)) * Du - 0.009 := by unfold cub ll; ring

/-! the four rows: coefficients in powers of `s`, `X = -.106 + .476 s` -/
theorem cubic_coeffs1 : ∃ c₀ c₁ c₂ c₃ : ℝ, c₂ < -0.102 ∧ 0 < c₃ ∧ c₃ < 0.014 ∧
    0.030 ≤ c₀ ∧ 0.030 ≤ c₀ + c₁ + c₂ + c₃ ∧ ∀ s X : ℝ, X = -0.106 + 0.476 * s →
      cub 0.5 X X (ch 0.8595 0.7830 X) (ch 0.4528 0.4449 X) (Dlow X) (Dup X)
        = c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 := by
  refine ⟨2585677001/46875000000, 195834821147/3000000000000, -102780736373/1000000000000, 6552316953/500000000000, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  rintro s X rfl
  unfold cub ch Dlow Dup ll; ring
theorem cubic_coeffs2 : ∃ c₀ c₁ c₂ c₃ : ℝ, c₂ < -0.135 ∧ 0 < c₃ ∧ c₃ < 0.025 ∧
    0.035 ≤ c₀ ∧ 0.035 ≤ c₀ + c₁ + c₂ + c₃ ∧ ∀ s X : ℝ, X = -0.106 + 0.476 * s →
      cub 0.5 X (-0.207) (ch 0.8472 0.7026 X) (ch 0.5227 0.6975 X) (Dlow X) (Dup X)
        = c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 := by
  refine ⟨102880474177/937500000000, 69096834443/1875000000000, -339804113957/2500000000000, 30962909523/1250000000000, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  rintro s X rfl
  unfold cub ch Dlow Dup ll; ring
theorem cubic_coeffs3 : ∃ c₀ c₁ c₂ c₃ : ℝ, c₂ < -0.092 ∧ 0 < c₃ ∧ c₃ < 0.011 ∧
    0.120 ≤ c₀ ∧ 0.120 ≤ c₀ + c₁ + c₂ + c₃ ∧ ∀ s X : ℝ, X = -0.106 + 0.476 * s →
      cub 0.63 X X (ch 0.7712 0.7083 X) (ch 0.3449 0.3409 X) (Dlow X) (Dup X)
        = c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 := by
  refine ⟨21655370299/117187500000, 7875073003/468750000000, -460515070379/5000000000000, 26937303029/2500000000000, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  rintro s X rfl
  unfold cub ch Dlow Dup ll; ring
theorem cubic_coeffs4 : ∃ c₀ c₁ c₂ c₃ : ℝ, c₂ < -0.109 ∧ 0 < c₃ ∧ c₃ < 0.033 ∧
    0.125 ≤ c₀ ∧ 0.125 ≤ c₀ + c₁ + c₂ + c₃ ∧ ∀ s X : ℝ, X = -0.106 + 0.476 * s →
      cub 0.63 X (-0.207) (ch 0.7593 0.5717 X) (ch 0.4215 0.5875 X) (Dlow X) (Dup X)
        = c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3 := by
  refine ⟨122391311369/468750000000, -873159787451/15000000000000, -273301999103/2500000000000, 20085206869/625000000000, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  rintro s X rfl
  unfold cub ch Dlow Dup ll; ring

/-- the ordinates `.9280, 1.2335` of the lower chord of `D₁` -/
theorem D_chord : Dlow (-0.106) = 0.9280 ∧ Dlow 0.37 = 1.2335 := by unfold Dlow; norm_num

/-! ### 8.6 -/

/-- `.586 < Q ≤ .70` for `Q = arcsin √((1-t)/(2p))`, `h = .63` -/
theorem Q_range {t : ℝ} (t0 : 0.5 ≤ t) (t1 : t ≤ 0.63) :
    0.586 < arcsin √((1 - t) / (2 * 0.6031)) ∧ arcsin √((1 - t) / (2 * 0.6031)) ≤ 0.70 := by
  have a : (0.586 : ℝ) < arcsin √(0.37 / 1.2062) := by num_bound
  have b : arcsin √(0.5 / 1.2062) ≤ (0.70 : ℝ) := by num_bound
  constructor
  · refine a.trans_le (monotone_arcsin (Real.sqrt_le_sqrt ?_))
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
  · refine (monotone_arcsin (Real.sqrt_le_sqrt ?_)).trans b
    norm_num; linarith

/-- `w ≤ .472`, `Q < 1.53 < π/2` -/
theorem w_range {x y : ℝ} (hx : x ≤ 0.765) (hy : y ≤ 0.765) (hq : 0.586 ≤ x + y) :
    |x - y| / 2 ≤ 0.472 ∧ x + y ≤ 1.53 ∧ 1.53 < π / 2 := by
  refine ⟨?_, by linarith, by linarith [pi_gt_d2]⟩
  have : |x - y| ≤ 0.944 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-- `.25(1.47) B w - .32 w² ≤ .106 B²` -/
theorem asym_quad (B w : ℝ) : 0.25 * 1.47 * B * w - 0.32 * w ^ 2 ≤ 0.106 * B ^ 2 := by
  nlinarith [sq_nonneg (w - 0.57421875 * B), sq_nonneg B]

/-- "the upper bound `1 + a + B/2 - 1.10 a B` for the sum of the two `HM` contact dots" -/
theorem contact_sum {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c ≤ 0.26) :
    contact (1 + a) (1 + b) + contact (1 + a) (1 + c) ≤ 1 + a + (b + c) / 2 - 1.10 * a * (b + c) := by
  have h1 := (contactBounds a b ha (by linarith) hb (by linarith)).2.1
  have h2 := (contactBounds a c ha (by linarith) hc (by linarith)).2.1
  linarith

/-- the coefficient of `B` from the two printed numbers, and the last line -/
theorem last_numbers : 0.649 < 0.875 - 0.589 / 2 + 0.26 * (1.0829 - Astar) + 0.25 * 0.4302 ∧
    (0.0072 + 0.1464 : ℝ) / 0.26 < 0.591 ∧ 0.9 * 1.47 / 2 * 0.46 < (0.589 * 1.10 : ℝ) ∧
    ∀ a B : ℝ, 0 ≤ a → 0 ≤ B → a + B ≤ 0.26 →
      0 < 0.0072 - 0.014 * a + (0.649 - 0.591 - 0.106 * 0.26) * B := by
  refine ⟨by linarith [Astar_lt], by norm_num, by norm_num, fun a B h1 h2 h3 => by nlinarith⟩

/-- `S_Z > .749` for `Z = π/2 - Q`, `Q ≤ .70`, and the sign of `L''` -/
theorem S_Z {Q : ℝ} (h0 : 0.586 ≤ Q) (h1 : Q ≤ 0.70) : 0.749 < circS 0.63 (π / 2 - Q) ∧
    -(2.92 * 0.63 * (1 - 0.63 ^ 2) * sin (2 * Q) / circS 0.63 (π / 2 - Q) ^ 2)
      + 1.178 * (1 - 0.63 ^ 2) * cos Q < 0 := by
  have p := pi_gt_d2
  rw [circS_compl]
  have n : (0.7646 : ℝ) < cos 0.70 := by num_bound
  have n' : cos 0.586 < (0.8332 : ℝ) := by num_bound
  have s : (0.92 : ℝ) < sin (2 * 0.586) := by num_bound
  have c1 := n.trans_le (cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h1)
  have c2 := (cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) h0).trans_lt n'
  have s1 := s.trans_le (sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith : 2 * 0.586 ≤ 2 * Q))
  have c1' : 0.7646 ^ 2 < cos Q ^ 2 := pow_lt_pow_left₀ c1 (by norm_num) two_ne_zero
  have c2' : cos Q ^ 2 < 0.8332 ^ 2 := pow_lt_pow_left₀ c2 (by linarith) two_ne_zero
  refine ⟨by norm_num at *; linarith, ?_⟩
  have S0 : 0 < 0.63 ^ 2 + (1 - 0.63 ^ 2) * cos Q ^ 2 := by norm_num; positivity
  have S1 : (0.63 ^ 2 + (1 - 0.63 ^ 2) * cos Q ^ 2) ^ 2 ≤ 0.8156 ^ 2 :=
    pow_le_pow_left₀ S0.le (by norm_num at *; linarith) 2
  have k : 1.178 * (1 - 0.63 ^ 2) * cos Q <
      2.92 * 0.63 * (1 - 0.63 ^ 2) * sin (2 * Q) / (0.63 ^ 2 + (1 - 0.63 ^ 2) * cos Q ^ 2) ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    have : 1.178 * (1 - 0.63 ^ 2) * cos Q * (0.63 ^ 2 + (1 - 0.63 ^ 2) * cos Q ^ 2) ^ 2 ≤
        1.178 * (1 - 0.63 ^ 2) * 0.8332 * 0.8156 ^ 2 :=
      mul_le_mul (by norm_num at *; linarith) S1 (by positivity) (by norm_num)
    norm_num at *; linarith
  linarith

end KeplerHand.HexHHM.Printed
