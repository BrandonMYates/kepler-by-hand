module

public import KeplerHand.Ch3B.Motion
public import KeplerHand.Ch2B.Angles
public import KeplerHand.Numerics
public import KeplerHand.Trig

/-! Chapter 3, free side: the right position `t = v`, table (S4). -/

@[expose] public section

open Real
namespace KeplerHand.Supported
variable {a b c X Y : ℝ}

/-- `(1+v)^{1/4}` between two parabolas -/
theorem quarter_par {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 0.26) :
    1 + v / 4 - 3 * v ^ 2 / 32 ≤ (1 + v) ^ (1 / 4 : ℝ) ∧
    (1 + v) ^ (1 / 4 : ℝ) ≤ 1 + v / 4 - 0.078 * v ^ 2 := by
  have e : ((1 + v) ^ (1 / 4 : ℝ)) ^ 4 = 1 + v := by
    rw [← rpow_natCast, ← rpow_mul (by linarith)]; norm_num
  have h0 : 0 ≤ (1 + v) ^ (1 / 4 : ℝ) := rpow_nonneg (by linarith) _
  generalize (1 + v) ^ (1 / 4 : ℝ) = q at *
  have hh := mul_nonneg hv0 (sub_nonneg.2 hv1)
  constructor <;> apply le_of_not_gt <;> intro hc
  · have h1 : q ^ 4 < (1 + v / 4 - 3 * v ^ 2 / 32) ^ 4 := by gcongr
    have e2 : (1 + v / 4 - 3 * v ^ 2 / 32) ^ 2 ≤ 1 + v / 2 - v ^ 2 / 8 := by nlinarith [pow_nonneg hv0 3]
    have e3 : (1 + v / 4 - 3 * v ^ 2 / 32) ^ 4 ≤ (1 + v / 2 - v ^ 2 / 8) ^ 2 := by
      calc _ = ((1 + v / 4 - 3 * v ^ 2 / 32) ^ 2) ^ 2 := by ring
        _ ≤ _ := by gcongr
    nlinarith [pow_nonneg hv0 3]
  · have h1 : (1 + v / 4 - 0.078 * v ^ 2) ^ 4 < q ^ 4 := by
      have : 0 ≤ 1 + v / 4 - 0.078 * v ^ 2 := by nlinarith
      gcongr
    have e2 : 1 + v / 2 - 0.0935 * v ^ 2 - 0.039 * v ^ 3 ≤ (1 + v / 4 - 0.078 * v ^ 2) ^ 2 := by
      nlinarith [pow_nonneg hv0 4]
    have e3 : (1 + v / 2 - 0.0935 * v ^ 2 - 0.039 * v ^ 3) ^ 2 ≤ (1 + v / 4 - 0.078 * v ^ 2) ^ 4 := by
      have : 0 ≤ 1 + v / 2 - 0.0935 * v ^ 2 - 0.039 * v ^ 3 := by nlinarith [pow_nonneg hv0 2, pow_nonneg hv0 3]
      calc _ ≤ ((1 + v / 4 - 0.078 * v ^ 2) ^ 2) ^ 2 := by gcongr
        _ = _ := by ring
    nlinarith [pow_nonneg hv0 2, pow_nonneg hv0 3, pow_nonneg hv0 4, mul_nonneg (pow_nonneg hv0 2) (sub_nonneg.2 hv1),
      mul_nonneg (pow_nonneg hv0 3) (sub_nonneg.2 hv1), mul_nonneg (pow_nonneg hv0 4) (sub_nonneg.2 hv1)]

/-- `√2 F₀` between two parabolas -/
theorem F0_par (h : Two a b c X Y) :
    1 - (X + Y - 1) / 2 - 0.625 * (X + Y - 1) ^ 2 - 0.70 * ((b + c) / 2) ^ 2
      ≤ √2 * √(gramD (X + Y - 1) X Y) ∧
    √2 * √(gramD (X + Y - 1) X Y) ≤ 1 - (X + Y - 1) / 2 - 0.50 * (X + Y - 1) ^ 2 := by
  have h0 := h.v0; have h1 := h.v1
  have d1 := h.d2
  have hyv := h.yv
  have hvy := h.vy
  have hy0 : 0 ≤ (b + c) / 2 := by linarith [h.h₂, h.h₃]
  have e : gramD (X + Y - 1) X Y = (1 + (X + Y - 1)) * ((1 - (X + Y - 1)) ^ 2 - (Y - X) ^ 2) / 2 := by
    unfold gramD; ring
  rw [e, ← sqrt_mul (by norm_num)]
  have a0 := sq_nonneg (Y - X)
  generalize X + Y - 1 = v at *
  generalize (Y - X) ^ 2 = d at *
  generalize (b + c) / 2 = y at *
  have hh := mul_nonneg h0 (sub_nonneg.2 h1)
  constructor
  · apply le_sqrt_of_sq_le
    set P := 1 - v / 2 - 0.625 * v ^ 2 - 0.70 * y ^ 2 with hP
    have k1 : (1 + v) * d ≤ (1 + v) * y ^ 2 := by gcongr
    have hy2 : y ^ 2 ≤ v ^ 2 := by gcongr
    have hyy : y ^ 2 ≤ 0.0169 := by nlinarith
    have hv2 : 0 ≤ v ^ 2 := by positivity
    have hY2 : 0 ≤ y ^ 2 := by positivity
    have hv3 : 0 ≤ v ^ 3 := by positivity
    have hy4 : y ^ 2 * y ^ 2 ≤ y ^ 2 * 0.0169 := by gcongr
    have k3 : v * y ^ 2 ≤ 0.26 * y ^ 2 - y ^ 3 := by nlinarith
    -- P² ≤ (1+v)((1-v)² - y²)
    have k2 : P ^ 2 ≤ (1 + v) * ((1 - v) ^ 2 - y ^ 2) := by
      rw [hP]
      nlinarith [mul_nonneg hv2 hY2, mul_nonneg hv2 (sub_nonneg.2 h1), mul_nonneg hv3 (sub_nonneg.2 h1), pow_nonneg hy0 3]
    linarith
  · have hp : 0 ≤ 1 - v / 2 - 0.50 * v ^ 2 := by nlinarith
    rw [sqrt_le_left (by positivity)]
    have k : (1 + v) * (1 - v) ^ 2 ≤ (1 - v / 2 - 0.50 * v ^ 2) ^ 2 := by
      have : (1 - v / 2 - 0.50 * v ^ 2) ^ 2 - (1 + v) * (1 - v) ^ 2 = (v * (1 - v)) ^ 2 / 4 := by ring
      nlinarith [sq_nonneg (v * (1 - v))]
    have : 0 ≤ (1 + v) * d := by positivity
    nlinarith [sq_nonneg (1 - v / 2 - 0.50 * v ^ 2)]

/-- `q²` in terms of the lifts -/
theorem Q_sq (h : Two a b c X Y) :
    |(Y - X) / (1 - (X + Y - 1))| ≤ 0.15 ∧
    ((Y - X) / (1 - (X + Y - 1))) ^ 2 ≤ ((b - c) / (2 - b - c)) ^ 2 ∧
    ((b - c) / (2 - b - c)) ^ 2 ≤ 1.3213 * ((b - c) / 2) ^ 2 := by
  have h1 : 0 < 1 - (X + Y - 1) := by linarith [h.v1]
  have h2 : 0 < 2 - b - c := by linarith [h.sum, h.h₁]
  have hbc : |b - c| ≤ 0.26 := abs_le.2 ⟨by linarith [h.h₁, h.h₂, h.sum], by linarith [h.h₁, h.h₃, h.sum]⟩
  have k : |(Y - X) / (1 - (X + Y - 1))| ≤ |(b - c) / (2 - b - c)| := by
    rw [abs_div, abs_div, abs_of_pos h1, abs_of_pos h2, div_le_div_iff₀ h1 h2]
    have := h.dq; linarith
  refine ⟨k.trans ?_, sq_le_sq.2 k, ?_⟩
  · rw [abs_div, abs_of_pos h2, div_le_iff₀ h2]; linarith [h.sum, h.h₁]
  · rw [div_pow, div_le_iff₀ (by positivity)]
    have : 1.74 ^ 2 ≤ (2 - b - c) ^ 2 := by gcongr; linarith [h.sum, h.h₁]
    have := mul_le_mul_of_nonneg_left this (sq_nonneg (b - c))
    nlinarith [sq_nonneg (b - c)]

/-- the angle at the right position -/
theorem Z0_ge (h : Two a b c X Y) :
    π - Astar - ang (X + Y - 1) X Y ≤ √2 / 3 * (X + Y - 1) - 0.169 * (X + Y - 1) ^ 2
      + 0.16 * ((b - c) / (2 - b - c)) ^ 2 := by
  obtain ⟨q1, q2, -⟩ := Q_sq h
  have r := (Ch2B.refAngles KeplerHand.sgnArctan (X := X) (Y := Y) (by linarith [h.X0]) (by linarith [h.X1])
    (by linarith [h.Y0]) (by linarith [h.Y1]) h.v0 (by linarith [h.v1]) q1).2.2.1
  have : 0 ≤ (X + Y - 1) ^ 2 * (0.26 - (X + Y - 1)) := mul_nonneg (sq_nonneg _) (by linarith [h.v1])
  nlinarith [sq_nonneg (X + Y - 1)]
theorem Z0_ge' (h : Two a b c X Y) :
    3.1415926535 - 1.2309594174 - ang (X + Y - 1) X Y ≤ 0.4714046 * (X + Y - 1) - 0.169 * (X + Y - 1) ^ 2
      + 0.2115 * ((b - c) / 2) ^ 2 := by
  obtain ⟨-, -, q3⟩ := Q_sq h
  have := Z0_ge h
  have k : √2 / 3 * (X + Y - 1) ≤ 0.4714046 * (X + Y - 1) := by
    have := sqrt_two_lt; have := h.v0; gcongr; linarith
  linarith [pi_gt, Astar_lt, sq_nonneg ((b - c) / 2)]

/-! ### the values at the right position. `e = ((b-c)/2)²`, `bc = y² - e`. -/
/-- `.16 M q² + .4425 bc ≤ χ y² + .16 s a y²/.87²`, with `q² ≤ e/.87²`, `bc = y² - e`, where
`.16 (M₀ + .26(.13))/.87² < χ` and `.4425 < χ`. The terms on the left use `.2115 ≥ .16/.87²`. -/
theorem chi_step {a y e M0 s M χ : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hy1 : y ≤ 0.13)
    (he0 : 0 ≤ e) (he : e ≤ y ^ 2) (hM : M = M0 + s * a + 0.26 * y)
    (h1 : 0.2115 * (M0 + 0.26 * 0.13) ≤ χ) (h2 : 0.4425 ≤ χ) :
    0.2115 * (M * e) + 0.4425 * (y ^ 2 - e) ≤ χ * y ^ 2 + 0.2115 * (s * a) * y ^ 2 := by
  have k1 : 0.2115 * (M0 + 0.26 * y) * e ≤ χ * e := mul_le_mul_of_nonneg_right (by linarith) he0
  have k2 : 0.4425 * (y ^ 2 - e) ≤ χ * (y ^ 2 - e) :=
    mul_le_mul_of_nonneg_right h2 (by linarith)
  have k3 : 0.2115 * (s * a) * e ≤ 0.2115 * (s * a) * y ^ 2 := by gcongr
  rw [hM]; linarith

theorem R0_poly_L {a y v e Z k M : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (hs : a + 2 * y ≤ 0.26)
    (he0 : 0 ≤ e) (he : e ≤ y ^ 2) (hv0 : a + y - 3 * (a * y) ≤ v) (hv1 : v ≤ a + y - 2.2 * (a * y))
    (hk : 0.5 + y - 1.5 * (y ^ 2 - e) ≤ k) (hM : M = 2.46 + 0.72 * a + 0.26 * y)
    (hZ : 3.1415926535 - 1.2309594174 - Z ≤ 0.4714046 * v - 0.169 * v ^ 2 + 0.2115 * e) :
    0.02229 - 0.023 * a + 0.076 * a ^ 2 + 0.121 * a ^ 3 + 0.293 * y - 0.235 * y ^ 2 ≤
      M * Z - (3.92 + 0.72 * a + 0.52 * y) * 1.23095941735 + 0.943 * a + 0.798 * (2 * y)
        + 0.295 * (k - v) := by
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hay := mul_nonneg ha hy
  have hv2 : a ^ 2 + y ^ 2 ≤ v ^ 2 := by
    have h0 : 0 ≤ a + y - 3 * (a * y) := by nlinarith
    have : (a + y - 3 * (a * y)) ^ 2 ≤ v ^ 2 := by gcongr
    nlinarith [mul_nonneg hay ha, mul_nonneg hay hy]
  have g : Z ≥ 1.9106332361 - 0.4714046 * (a + y - 2.2 * (a * y)) + 0.169 * (a ^ 2 + y ^ 2) - 0.2115 * e := by
    linarith
  have g1 := mul_le_mul_of_nonneg_left g hM0
  have g3 := chi_step (χ := 0.528) ha (by norm_num : (0:ℝ) ≤ 0.72) (by linarith) he0 he hM
    (by norm_num) (by norm_num)
  rw [hM] at g1 g3 ⊢
  nlinarith [mul_nonneg hay ha, mul_nonneg hay hy, pow_nonneg ha 3, pow_nonneg hy 3,
    mul_nonneg hay (by linarith : 0 ≤ 0.26 - a - 2 * y), mul_nonneg hy (mul_nonneg hy (by linarith : 0 ≤ 0.13 - y))]

theorem R0_poly_H {a y v e Z k M : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (hs : a + 2 * y ≤ 0.26)
    (he0 : 0 ≤ e) (he : e ≤ y ^ 2) (hv0 : a + y - 3 * (a * y) ≤ v) (hv1 : v ≤ a + y - 2.2 * (a * y))
    (hk : k ≤ 0.5 + y) (hM : M = 2.92 + 0.26 * a + 0.26 * y)
    (hZ : 3.1415926535 - 1.2309594174 - Z ≤ 0.4714046 * v - 0.169 * v ^ 2 + 0.2115 * e) :
    0.03994 - 0.107 * a + 0.076 * y + 0.37 * a ^ 2 - 0.262 * y ^ 2 ≤
      M * Z - (4.38 + 0.26 * a + 0.52 * y) * 1.23095941735 + 0.798 * a + 0.798 * (2 * y)
        - 0.295 * (k - v) ∧
    0.02494 + 0.12 * y + 0.37 * a ^ 2 ≤
      M * Z - (4.38 + 0.26 * a + 0.52 * y) * 1.23095941735 + 0.875 * a + 0.875 * (2 * y)
        - 0.325 * (k - v) := by
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hay := mul_nonneg ha hy
  have hv2 : a ^ 2 + y ^ 2 ≤ v ^ 2 := by
    have h0 : 0 ≤ a + y - 3 * (a * y) := by nlinarith
    have : (a + y - 3 * (a * y)) ^ 2 ≤ v ^ 2 := by gcongr
    nlinarith [mul_nonneg hay ha, mul_nonneg hay hy]
  -- the coefficient of `v` is `-M ρ + τ < 0`
  have g : Z ≥ 1.9106332361 - 0.4714046 * v + 0.169 * (a ^ 2 + y ^ 2) - 0.2115 * y ^ 2 := by
    linarith
  have g1 := mul_le_mul_of_nonneg_left g hM0
  have g2 := mul_le_mul_of_nonneg_left hv1 (by rw [hM]; linarith : 0 ≤ 0.4714046 * M - 0.295)
  have g3 := mul_le_mul_of_nonneg_left hv1 (by rw [hM]; linarith : 0 ≤ 0.4714046 * M - 0.325)
  have g0 : Z ≥ 1.9106332361 - 0.4714046 * v + 0.169 * (a ^ 2 + y ^ 2) - 0.2115 * e := by
    linarith
  have g4 := mul_le_mul_of_nonneg_left g0 hM0
  have g5 := chi_step (χ := 0.632) ha (by norm_num : (0:ℝ) ≤ 0.26) (by linarith) he0 he hM
    (by norm_num) (by norm_num)
  have g6 : 0 ≤ y ^ 2 - e := by linarith
  rw [hM] at g1 g2 g3 g4 g5 ⊢
  constructor <;> nlinarith [mul_nonneg hay ha, mul_nonneg hay hy, pow_nonneg ha 3, pow_nonneg hy 3,
    mul_nonneg hay (by linarith : 0 ≤ 0.26 - a - 2 * y), mul_nonneg hy (by linarith : 0 ≤ 0.13 - y),
    mul_nonneg hy (mul_nonneg hy (by linarith : 0 ≤ 0.13 - y))]

/-! ### the slopes. `ω = p/√2`, with `p = .295` in Chapter 3 and `p = .325` in Chapter 6; `G = √2 F₀`. -/
theorem omega_bounds : 0.208596 ≤ 0.295 / √2 ∧ 0.295 / √2 ≤ 0.208597 ∧
    0.229809 ≤ 0.325 / √2 ∧ 0.325 / √2 ≤ 0.22981 := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h0 : 0 < √2 := by positivity
  have l : 1.4142135 ≤ √2 := by apply le_sqrt_of_sq_le; norm_num
  have u : √2 ≤ 1.4142136 := by rw [sqrt_le_left (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ h0]; linarith
  · rw [div_le_iff₀ h0]; linarith
  · rw [le_div_iff₀ h0]; linarith
  · rw [div_le_iff₀ h0]; linarith

theorem omega_mul (p F : ℝ) : p / √2 * (√2 * F) = p * F := by
  have : √2 ≠ 0 := by positivity
  field_simp

/-- the four displayed bounds for `σ_L` and `σ_H` -/
theorem sig_disp {a y v q G ω : ℝ} (hω0 : 0.208596 ≤ ω) (hω1 : ω ≤ 0.208597)
    (q0 : 1 + v / 4 - 3 * v ^ 2 / 32 ≤ q) (q1 : q ≤ 1 + v / 4 - 0.078 * v ^ 2)
    (F0 : 1 - v / 2 - 0.625 * v ^ 2 - 0.70 * y ^ 2 ≤ G) (F1 : G ≤ 1 - v / 2 - 0.50 * v ^ 2) :
    -0.20 + ω + 0.72 * a + 0.26 * y - (0.665 + ω / 2) * v + 0.077 * v ^ 2 - 0.147 * y ^ 2
      ≤ 2.46 + 0.72 * a + 0.26 * y - 2.66 * q + ω * G ∧
    2.46 + 0.72 * a + 0.26 * y - 2.66 * q + ω * G
      ≤ -0.20 + ω + 0.72 * a + 0.26 * y - (0.665 + ω / 2) * v + 0.146 * v ^ 2 ∧
    0.26 - ω + 0.26 * (a + y) - (0.665 - ω / 2) * v + 0.311 * v ^ 2
      ≤ 2.92 + 0.26 * a + 0.26 * y - 2.66 * q - ω * G ∧
    2.92 + 0.26 * a + 0.26 * y - 2.66 * q - ω * G
      ≤ 0.26 - ω + 0.26 * (a + y) - (0.665 - ω / 2) * v + 0.380 * v ^ 2 + 0.147 * y ^ 2 := by
  have hω : 0 ≤ ω := by linarith
  have g0 := mul_le_mul_of_nonneg_left F0 hω
  have g1 := mul_le_mul_of_nonneg_left F1 hω
  have v2 := sq_nonneg v
  have y2 := sq_nonneg y
  have a1 := mul_le_mul_of_nonneg_right hω0 v2
  have a2 := mul_le_mul_of_nonneg_right hω1 v2
  have a3 := mul_le_mul_of_nonneg_right hω1 y2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem sig_poly_L {a y v σ ω : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (hs : a + 2 * y ≤ 0.26)
    (hω0 : 0.208596 ≤ ω) (hω1 : ω ≤ 0.208597)
    (hv0 : a + y - 3 * (a * y) ≤ v) (hv1 : v ≤ a + y) (hva : a + 0.327 * y ≤ v) (hv : v ≤ 0.26)
    (l : -0.20 + ω + 0.72 * a + 0.26 * y - (0.665 + ω / 2) * v + 0.077 * v ^ 2 - 0.147 * y ^ 2 ≤ σ)
    (u : σ ≤ -0.20 + ω + 0.72 * a + 0.26 * y - (0.665 + ω / 2) * v + 0.146 * v ^ 2) :
    0.0085 - 0.05 * a - 0.52 * y + 0.077 * a ^ 2 ≤ σ ∧ σ ≤ 0.0086 + 0.022 * y := by
  have hay := mul_nonneg ha hy
  have hv2 : a ^ 2 + y ^ 2 ≤ v ^ 2 := by
    have h0 : 0 ≤ a + y - 3 * (a * y) := by nlinarith
    have : (a + y - 3 * (a * y)) ^ 2 ≤ v ^ 2 := by gcongr
    nlinarith [mul_nonneg hay ha, mul_nonneg hay hy]
  have hv00 : 0 ≤ v := by linarith
  have hy2 : y ^ 2 ≤ 0.13 * y := by nlinarith
  have hv3 : v ^ 2 ≤ 0.26 * v := by nlinarith
  have w0 := mul_le_mul_of_nonneg_right hω0 hv00
  have w1 := mul_le_mul_of_nonneg_right hω1 hv00
  constructor
  · linarith
  · linarith

/-- the common step `v ≤ a+y ≤ 1.25v` -/
theorem ay_le {a y v : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (hs : a + 2 * y ≤ 0.26)
    (hv0 : a + y - 3 * (a * y) ≤ v) : a + y ≤ 1.25 * v := by
  have : 0 ≤ (a + y) * (0.26 - (a + y)) := mul_nonneg (by linarith) (by linarith)
  nlinarith [sq_nonneg (a - y)]

theorem sig_poly_H {a y v σ ω : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (hs : a + 2 * y ≤ 0.26)
    (hω0 : 0.208596 ≤ ω) (hω1 : ω ≤ 0.208597)
    (hv0 : a + y - 3 * (a * y) ≤ v) (hv1 : v ≤ a + y) (hv : v ≤ 0.26)
    (l : 0.26 - ω + 0.26 * (a + y) - (0.665 - ω / 2) * v + 0.311 * v ^ 2 ≤ σ)
    (u : σ ≤ 0.26 - ω + 0.26 * (a + y) - (0.665 - ω / 2) * v + 0.380 * v ^ 2 + 0.147 * y ^ 2) :
    -0.006 ≤ σ ∧ σ ≤ 0.0515 - 0.117 * a := by
  have hvu := ay_le ha hy hs hv0
  have hv00 : 0 ≤ v := by linarith
  have w0 := mul_le_mul_of_nonneg_right hω0 hv00
  have w1 := mul_le_mul_of_nonneg_right hω1 hv00
  have hsl : v ^ 2 ≤ v * (a + y) ∧ v * (a + y) ≤ (a + y) * (a + y) ∧ 0 ≤ a * (0.26 - a - 2 * y) ∧
      0 ≤ y * (0.26 - a - 2 * y) := by
    refine ⟨by nlinarith, by nlinarith, mul_nonneg ha (by linarith), mul_nonneg hy (by linarith)⟩
  obtain ⟨z1, z2, z3, z4⟩ := hsl
  constructor
  · nlinarith [sq_nonneg (v - 0.26)]
  · nlinarith [z1, z2, z3, z4, sq_nonneg (a - y)]

/-- the same with the price `.325` of Chapter 6 -/
theorem sig_poly_H6 {a y v q F : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (hs : a + 2 * y ≤ 0.26)
    (hv0 : a + y - 3 * (a * y) ≤ v) (hv1 : v ≤ a + y - 2.2 * (a * y)) (hv : v ≤ 0.26)
    (q0 : 1 + v / 4 - 3 * v ^ 2 / 32 ≤ q) (q1 : q ≤ 1 + v / 4 - 0.078 * v ^ 2)
    (F0 : 0.707106 * (1 - v / 2 - 0.625 * v ^ 2 - 0.70 * y ^ 2) ≤ F)
    (F1 : F ≤ 0.707107 * (1 - v / 2 - 0.50 * v ^ 2)) :
    -0.02722 ≤ 2.92 + 0.26 * a + 0.26 * y - 2.66 * q - 0.325 * F ∧
    2.92 + 0.26 * a + 0.26 * y - 2.66 * q - 0.325 * F ≤ 0.0303 - 0.117 * a + 0.0183 * v := by
  have hay := mul_nonneg ha hy
  have hvu : a + y ≤ 1.25 * v := by
    have : 0 ≤ (a + y) * (0.26 - (a + y)) := mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg (a - y)]
  have hv' : v ≤ a + y := by linarith
  have hv00 : 0 ≤ v := by linarith
  have hy2 : y ^ 2 ≤ 0.13 * y := by nlinarith
  have hv3 : v ^ 2 ≤ 0.26 * v := by nlinarith
  have hsl : v ^ 2 ≤ v * (a + y) ∧ v * (a + y) ≤ (a + y) * (a + y) ∧ 0 ≤ a * (0.26 - a - 2 * y) ∧
      0 ≤ y * (0.26 - a - 2 * y) := by
    refine ⟨by nlinarith, by nlinarith, mul_nonneg ha (by linarith), mul_nonneg hy (by linarith)⟩
  obtain ⟨w1, w2, w3, w4⟩ := hsl
  refine ⟨?_, ?_⟩
  · nlinarith [sq_nonneg (v - 0.26)]
  · nlinarith [w1, w2, w3, w4, sq_nonneg (a - y)]

theorem F0_dec {G F v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 0.26) (hG : √2 * F = G) (hF : 0 ≤ F)
    {l : ℝ} (hl : l ≤ G) (hu : G ≤ 1 - v / 2 - 0.50 * v ^ 2) (hl0 : 0 ≤ l) :
    0.707106 * l ≤ F ∧ F ≤ 0.707107 * (1 - v / 2 - 0.50 * v ^ 2) := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have l2 : 1.4142135 ≤ √2 := by apply le_sqrt_of_sq_le; norm_num
  have u2 : √2 ≤ 1.4142136 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have e : F = √2 / 2 * G := by rw [← hG]; linear_combination (-(F / 2)) * h2
  have hu0 : 0 ≤ 1 - v / 2 - 0.50 * v ^ 2 := by nlinarith
  rw [e]
  constructor
  · calc _ ≤ √2 / 2 * l := by gcongr; linarith
      _ ≤ _ := by gcongr
  · calc _ ≤ √2 / 2 * (1 - v / 2 - 0.50 * v ^ 2) := by gcongr
      _ ≤ _ := by gcongr; linarith

end KeplerHand.Supported
