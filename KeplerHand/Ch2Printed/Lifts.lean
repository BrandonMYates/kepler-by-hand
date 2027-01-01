module

public import KeplerHand.Ch2C.Table
public import KeplerHand.Ch2C.Bridge

/-! Sections 2.7 "Separating the lifts" and 2.8 "Checking just the ends", as printed.
The proof is in `Ch2C`: `F17` is `F` of (2.17), `eq17`, `eq18`, `eq19`, `eq20_zero`, `eq20_y`, `eq21`,
`eq22` the numbered formulas, `table` the 48 minima. Here are the side numbers and displayed lines
that those files use inside a proof. -/

@[expose] public section

namespace KeplerHand.Ch2Printed
open KeplerHand.Ch2 KeplerHand.Ch2C Lab

/-! ### Formula (2.17) -/

/-- `M f'(v) > .74 > |L|λ/3` throughout `[0,.316]` -/
theorem slope_covers {M v L l : ℝ} (hM : 2 ≤ M) (v1 : v ≤ 0.316) (hL : |L| ≤ 0.81)
    (l0 : 0 ≤ l) (l1 : l ≤ 2.251) :
    HasDerivAt ff (RB - 0.3928 * v + 0.309 * v ^ 2) v ∧
      0.74 < M * (RB - 0.3928 * v + 0.309 * v ^ 2) ∧ |L| * l / 3 < 0.74 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := hasDerivAt_id v
    refine (((h.const_mul RB).sub ((h.pow 2).const_mul 0.1964)).add
      ((h.pow 3).const_mul 0.103)).congr_deriv ?_
    simp; ring
  · have : 0.371 ≤ RB - 0.3928 * v + 0.309 * v ^ 2 := by
      unfold RB; nlinarith [sq_nonneg (v - 0.316)]
    nlinarith
  · nlinarith [abs_nonneg L, mul_le_mul hL l1 l0 (by norm_num)]

/-- in row 7, `δq = .115(b-c)(1+q)` -/
theorem delta_q {b c : ℝ} (h : 2 - b - c ≠ 0) :
    dl F L b c * qr b c = 0.115 * (b - c) * (1 + qr b c) := by
  unfold dl W qr; norm_num [wt, sl]; field_simp; ring

/-- the series of the cube root through degrees two and five bound it from below and above, and
`1/9 - 5w/81 + 10w²/243 - 22w³/729 > .093` on `[0,.316]` -/
theorem cube_series {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 0.316) :
    1 + w / 3 - w ^ 2 / 9 ≤ (1 + w) ^ (1/3 : ℝ) ∧
    (1 + w) ^ (1/3 : ℝ) ≤ 1 + w / 3 - w ^ 2 * (1/9 - 5 * w / 81 + 10 * w ^ 2 / 243 - 22 * w ^ 3 / 729) ∧
    0.093 < 1/9 - 5 * w / 81 + 10 * w ^ 2 / 243 - 22 * w ^ 3 / 729 := by
  have w3 : w ^ 3 ≤ 0.316 * w ^ 2 := by nlinarith [mul_nonneg (sq_nonneg w) (sub_nonneg.2 h1)]
  have k : 0.093 < 1/9 - 5 * w / 81 + 10 * w ^ 2 / 243 - 22 * w ^ 3 / 729 := by
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
  refine ⟨by have := cube_lo h0 h1; linarith, ?_, k⟩
  have h := cube_id (z := 1 + w) (by linarith)
  set z := 1/9 - 5 * w / 81 + 10 * w ^ 2 / 243 - 22 * w ^ 3 / 729 with hz
  have z1 : z ≤ 1 := by rw [hz]; nlinarith [pow_nonneg h0 3]
  have hn : 0 ≤ 1 + w / 3 - w ^ 2 * z := by nlinarith [mul_nonneg (sq_nonneg w) (sub_nonneg.2 z1)]
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hn ?_
  rw [h, ← sub_nonneg]
  have e : (1 + w / 3 - w ^ 2 * z) ^ 3 - (1 + w) = w ^ 6 * (154/2187 - 22/2187 * w + 11/6561 * w ^ 2
      + 539/531441 * w ^ 3 - 1078/531441 * w ^ 4 + 1274/531441 * w ^ 5 - 11956/14348907 * w ^ 6
      + 1540/4782969 * w ^ 7 - 4840/43046721 * w ^ 8 + 10648/387420489 * w ^ 9) := by rw [hz]; ring
  rw [e]
  have w1 : w ≤ 1 := by linarith
  have p4 := pow_le_one₀ h0 w1 (n := 4)
  have p6 := pow_le_one₀ h0 w1 (n := 6)
  have p8 := pow_le_one₀ h0 w1 (n := 8)
  refine mul_nonneg (by positivity) ?_
  linarith [pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 5, pow_nonneg h0 7, pow_nonneg h0 9]

/-! ### First separate `a` -/

/-- the two steps `(f(a)+f(y)-f(x))/(ay) ≥ .3928 - .309z + 2.2f'(z) ≥ j(z)`; the second holds at
`.39` by value and slope of the convex quadratic. Also `.26 j(z) < R`. -/
theorem j_bound {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 0.39) :
    jz z ≤ 0.3928 - 0.309 * z + 2.2 * (RB - 0.3928 * z + 0.309 * z ^ 2) ∧ 0.26 * jz z < RB := by
  unfold jz RB
  constructor
  · nlinarith [sq_nonneg (z - 0.39)]
  · linarith

theorem f_split {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (hz : a + y ≤ 0.39) :
    (0.3928 - 0.309 * (a + y) + 2.2 * (RB - 0.3928 * (a + y) + 0.309 * (a + y) ^ 2)) * (a * y) ≤
      ff a + ff y - ff (a + y - 2.2 * a * y) := by
  have hay := mul_nonneg ha hy
  have e : ff a + ff y - ff (a + y - 2.2 * a * y) -
      (0.3928 - 0.309 * (a + y) + 2.2 * (RB - 0.3928 * (a + y) + 0.309 * (a + y) ^ 2)) * (a * y) =
      (2.2 * a * y) ^ 2 * (0.1964 - 0.103 * (2 * (a + y) + (a + y - 2.2 * a * y))) := by
    unfold ff; ring
  have : 0 ≤ (2.2 * a * y) ^ 2 * (0.1964 - 0.103 * (2 * (a + y) + (a + y - 2.2 * a * y))) :=
    mul_nonneg (sq_nonneg _) (by nlinarith)
  linarith

/-- `H` in (2.20): `2k + 2.2(1/3 - k(z+x)) ∈ [.56, .956]` for `p = 0`, and between `.69` and
`3.2/(3(1+y))` for `p = y` -/
theorem H_zero {k z x : ℝ} (hk : k = 0.093 ∨ k = 1/9) (h0 : 0 ≤ z + x) (h1 : z + x ≤ 0.78) :
    0.56 ≤ 2 * k + 2.2 * (1/3 - k * (z + x)) ∧ 2 * k + 2.2 * (1/3 - k * (z + x)) ≤ 0.956 := by
  rcases hk with rfl | rfl <;> constructor <;> linarith
theorem H_y {k a y : ℝ} (hk : k = 0.093 ∨ k = 1/9) (ha : 0 < a) (ha1 : a ≤ 0.26) (hy : 0 < y)
    (hy1 : y ≤ 0.26) :
    let G : ℝ → ℝ := fun w => w / 3 - k * w ^ 2
    0.69 ≤ (G a - G (a * (1 - 2.2 * y) / (1 + y))) / (a * y) ∧
      (G a - G (a * (1 - 2.2 * y) / (1 + y))) / (a * y) ≤ 3.2 / (3 * (1 + y)) := by
  intro G
  have h1y : 0 < 1 + y := by linarith
  set w := a * (1 - 2.2 * y) / (1 + y) with hw
  have ew : a - w = 3.2 * (a * y) / (1 + y) := by rw [hw]; field_simp; ring
  have w0 : 0 ≤ w := div_nonneg (mul_nonneg ha.le (by linarith)) h1y.le
  have wa : w ≤ a := by
    have : 0 ≤ a - w := by rw [ew]; positivity
    linarith
  have e : (G a - G w) / (a * y) = 3.2 / (1 + y) * (1/3 - k * (a + w)) := by
    have e2 : G a - G w = (a - w) * (1/3 - k * (a + w)) := by simp only [G]; ring
    rw [e2, ew]; field_simp
  have s0 : (0.275:ℝ) ≤ 1/3 - k * (a + w) := by rcases hk with rfl | rfl <;> linarith
  have s1 : 1/3 - k * (a + w) ≤ 1/3 := by rcases hk with rfl | rfl <;> linarith
  have i0 : (3.2/1.26 : ℝ) ≤ 3.2 / (1 + y) :=
    div_le_div_of_nonneg_left (by norm_num) h1y (by linarith)
  rw [e]
  constructor
  · exact le_trans (by norm_num) (mul_le_mul i0 s0 (by norm_num) (by positivity))
  · have := mul_le_mul_of_nonneg_left s1 (by positivity : 0 ≤ 3.2 / (1 + y))
    exact this.trans (le_of_eq (by field_simp))

/-- the closing numbers: `ΔF ≥ κ = 1.30 + 1.60 L₋` -/
theorem a_numbers : 6 * 0.115 * 0.9428 < (0.651 : ℝ) ∧ 0.16 * 1.15 * 0.1202 < (0.023 : ℝ) ∧
    0.16 * 1.15 * 0.23 < (0.043 : ℝ) ∧
    (1.89 : ℝ) - 0.043 - 2.16 * 0.62 > 1.30 - 1.60 * 0.62 ∧
    (2.14 : ℝ) - 0.043 - 2.37 * 0.81 > 1.30 - 1.60 * 0.81 ∧
    (2.14 : ℝ) - 0.651 > 1.30 ∧ (1.89 : ℝ) - 0.023 > 1.30 := by norm_num

/-! ### Now separate `b, c` at `a = 0` -/

/-- the `LN` term of the mixed derivative is below `.08` in magnitude for `p = 0` -/
theorem LN_small {k B s y L : ℝ} (hk : k = 0.093 ∨ k = 1/9) (hL : |L| ≤ 0.64) (s0 : 0 ≤ s)
    (s1 : s ≤ 0.665) (B1 : 0 ≤ B) (B2 : B ≤ 2.13) (y0 : 0 ≤ y) (y1 : y ≤ 0.26) :
    |L * (k * B - s * (1/3 - 2 * k * y)) / 2| < 0.08 := by
  have g0 : 0 ≤ 1 / 3 - 2 * k * y := by rcases hk with rfl | rfl <;> linarith
  have g1 : 1 / 3 - 2 * k * y ≤ 1 / 3 := by rcases hk with rfl | rfl <;> nlinarith
  have u1 := mul_nonneg s0 g0
  have u2 := mul_le_mul s1 g1 g0 (by norm_num)
  have v1 : 0 ≤ k * B := by rcases hk with rfl | rfl <;> positivity
  have v2 : k * B ≤ 2.13 / 9 := by rcases hk with rfl | rfl <;> linarith
  have w : |(k * B - s * (1 / 3 - 2 * k * y)) / 2| ≤ 0.12 := by rw [abs_le]; constructor <;> linarith
  rw [mul_div_assoc, abs_mul]
  exact (mul_le_mul hL w (abs_nonneg _) (by norm_num)).trans_lt (by norm_num)

/-- the first expression is positive in every row, and more than `.075` on `FL` -/
theorem mix_f_pos {M s : ℝ} (hM : 2 ≤ M) (hs : s ≤ 0.92) :
    0 < (0.232 * M - RB * s) / 4 ∧ (0.075 : ℝ) < (0.232 * 2.23 - RB * 0.46) / 4 := by
  unfold RB; constructor
  · linarith
  · norm_num

/-- on `HL` with `b < c`, the `b` derivative of `E = δq(.948+.16y-L)` is
`(.02q+δ(1+q)/D')(.948+.16y-L)+.08δq > 0`, with `.0552 ≤ δ ≤ .1202` -/
theorem HL_E_deriv {b c D : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc1 : c ≤ 0.26) (hL : D ≤ 0.64) :
    HasDerivAt (fun b => dl H L b c * qr b c * (0.948 + 0.16 * ((b + c) / 2) - D))
      ((0.02 * qr b c + dl H L b c * (1 + qr b c) / (2 - b - c)) * (0.948 + 0.16 * ((b + c) / 2) - D)
        + 0.08 * dl H L b c * qr b c) b ∧
    0.0552 ≤ dl H L b c ∧ dl H L b c ≤ 0.1202 ∧
    0 < (0.02 * qr b c + dl H L b c * (1 + qr b c) / (2 - b - c)) *
      (0.948 + 0.16 * ((b + c) / 2) - D) + 0.08 * dl H L b c * qr b c := by
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 < 2 - b - c := by linarith
  have ed (b : ℝ) : dl H L b c = 0.115 + 0.02 * b - 0.23 * c := by norm_num [dl, W, wt, sl]; ring
  have e1 := (q_rel hd).1
  refine ⟨?_, by rw [ed]; linarith, by rw [ed]; linarith, ?_⟩
  · have h1 : HasDerivAt (fun b : ℝ => dl H L b c) 0.02 b := by
      simp only [ed]
      simpa using (((hasDerivAt_id b).const_mul 0.02).const_add 0.115).sub_const (0.23 * c)
    have h2 := (((y_b (b := b) (c := c)).const_mul 0.16).const_add 0.948).sub_const D
    refine ((h1.mul (q_b (b := b) (c := c) hd.ne')).mul h2).congr_deriv ?_
    simp only [Pi.mul_apply]; rw [e1]; ring
  · have hq := (qr_bounds hb (by linarith) hc hc1).1
    obtain ⟨q0, q1⟩ := abs_le.1 hq
    have hqb : 0.425 ≤ (1 + qr b c) / (2 - b - c) := by rw [le_div_iff₀ hd]; linarith
    have hδ : 0.0552 ≤ dl H L b c := by rw [ed]; linarith
    have hδ1 : dl H L b c ≤ 0.1202 := by rw [ed]; linarith
    rw [mul_div_assoc]
    generalize (1 + qr b c) / (2 - b - c) = Q at *
    generalize qr b c = q at *
    generalize dl H L b c = δ at *
    have ht : 0.308 ≤ 0.948 + 0.16 * ((b+c)/2) - D := by linarith
    generalize 0.948 + 0.16 * ((b+c)/2) - D = t at *
    have s1 : 0.02046 ≤ 0.02 * q + δ * Q := by
      have := mul_le_mul hδ hqb (by norm_num) (by linarith)
      linarith
    have s2 := mul_le_mul s1 ht (by norm_num) (by linarith)
    have s3 : -(0.1202 * 0.15) ≤ δ * q := by nlinarith
    nlinarith

/-- on `FL`: `.32(2.23)(.9325)/(D')² - .23(1.80)/D' > -.042` for `D' ≤ 2` -/
theorem FL_number {d : ℝ} (d0 : 0 < d) (d2 : d ≤ 2) :
    -0.042 < 0.32 * 2.23 * 0.9325 / d ^ 2 - 0.23 * 1.80 / d := by
  have hu : 1 / 2 ≤ 1 / d := one_div_le_one_div_of_le d0 d2
  have e : 0.32 * 2.23 * 0.9325 / d ^ 2 - 0.23 * 1.80 / d =
    0.32 * 2.23 * 0.9325 * (1 / d) ^ 2 - 0.23 * 1.80 * (1 / d) := by field_simp
  rw [e]; nlinarith [mul_self_nonneg (1 / d - 1 / 2)]

/-- the ranges of `B` used for (2.20): for `p = 0`, `1.81 ≤ B ≤ 2.13`, `-.368 ≤ (B-B₀)/y ≤ .665`;
for `p = y`, `B ≥ 2.212`, `B/(1+y) ≤ 2.218`, `0 ≤ (B-B₀)/y ≤ .72` -/
theorem B_ranges {b c : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 0.26) (hc : 0 ≤ c) (hc1 : c ≤ 0.26)
    (hy : 0 < (b + c) / 2) :
    (∀ j k, (j = L ∧ k = L) ∨ (j = H ∧ k = L) → 1.81 ≤ BB j k b c ∧ BB j k b c ≤ 2.13 ∧
      -0.368 ≤ (BB j k b c - Bz j k) / ((b + c) / 2) ∧
      (BB j k b c - Bz j k) / ((b + c) / 2) ≤ 0.665) ∧
    (∀ j k, (j = H ∧ k = H) ∨ (j = F ∧ k = L) → 2.212 ≤ BB j k b c ∧
      BB j k b c / (1 + (b + c) / 2) ≤ 2.218 ∧ 0 ≤ (BB j k b c - Bz j k) / ((b + c) / 2) ∧
      (BB j k b c - Bz j k) / ((b + c) / 2) ≤ 0.72) := by
  have h1 : 0 < 1 + (b + c) / 2 := by linarith
  constructor <;> rintro j k (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    simp only [BB, Bz, Bb, Bc, le_div_iff₀ hy, div_le_iff₀ hy, div_le_iff₀ h1] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- on `FL` at `b = c`, as `c` passes `b`: the `b` derivative of `E` increases from zero (`L ≤ 0`)
or `.115(.9428-L)` (`L ≥ 0`) to `.115(.948+.16y-L)` -/
theorem FL_jump {b D : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 0.26) (hD : D ≤ 0.64) :
    E1b D b b = 0.115 * (0.948 + 0.16 * ((b + b) / 2) - D) ∧
    HasDerivAt (fun b' => 0.115 * (b' - b) * (0.9428 - D)) (0.115 * (0.9428 - D)) b ∧
    0 < E1b D b b ∧ 0.115 * (0.9428 - D) < E1b D b b := by
  have e : E1b D b b = 0.115 * (0.948 + 0.16 * ((b + b) / 2) - D) := by
    have h : 2 - b - b ≠ 0 := by have : 0 < 2 - b - b := by linarith
                                 exact this.ne'
    have h' : 1 - b ≠ 0 := by have : 0 < 1 - b := by linarith
                              exact this.ne'
    have q : qb b b * (1 - b) = 1 / 2 := by
      unfold qb; rw [show 2 - b - b = 2 * (1 - b) by ring]; field_simp
    have q0 : qr b b = 0 := by simp [qr]
    unfold E1b; rw [q0]; linear_combination 0.23 * (0.948 + 0.16 * ((b + b) / 2) - D) * q
  refine ⟨e, ?_, by rw [e]; linarith, by rw [e]; linarith⟩
  exact ((((hasDerivAt_id b).sub_const b).const_mul 0.115).mul_const (0.9428 - D)).congr_deriv
    (by ring)

/-! ### Endpoint lifts -/

/-- the displayed form of `h_j(t)`, `t > 0`: `V = M₀ + st/2`, `d = 1 - t/2`, `B = B₀ + B₁t`,
`w = t/2` for `p = 0` (`ε = 1`) and `w = 0` otherwise (`ε = 0`) -/
theorem h_display {p s m0 B0 β e u Dd L t : ℝ} (posL : Bool) {ε : ℝ} (hε : ε = 0 ∨ ε = 1)
    (h0 : 0 < t) :
    hc p s m0 (kG posL) ε B0 β e u Dd L t =
      p - 1/2 * s * (3 * AB - piB) - (m0 + s * t / 2) * ff (t / 2) / t
        + L * (s / 2 - β - (B0 + β * t) * GG posL (ε * (t / 2)) / t)
        - 0.04 * (m0 + s * t / 2) * t / (1 - t / 2) ^ 2
        + (e - u * ((Dd - 0.23 * t) * (0.948 + 0.08 * t - L) / (2 * (1 - t / 2)))) := by
  have a1 : ff (t / 2) / t = RB / 2 - 0.0491 * t + 0.012875 * t ^ 2 := by
    unfold ff; field_simp; ring
  have a2 : GG posL (ε * (t / 2)) / t = ε * (1 / 6 - kG posL * t / 4) := by
    unfold GG
    rcases hε with rfl | rfl
    · simp
    · field_simp; ring
  rw [mul_div_assoc, mul_div_assoc (B0 + β * t), a1, a2]
  unfold hc TT; ring

/-- the three parts of the second derivative -/
theorem second_deriv_parts {s m0 k L β t Dd : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 0.46) (hm : 2 ≤ m0)
    (hk : k = 0.093 ∨ k = 1/9) (hL : |L| ≤ 0.64) (hβ : |β| ≤ 0.333) (h0 : 0 ≤ t) (h1 : t ≤ 0.26) :
    -0.02575 * m0 + 0.0491 * s - 0.038625 * s * t + L * β * k / 2 ≤
      -0.02575 * m0 + 0.0491 * s + 0.64 * 0.333 / 18 ∧
    -0.02575 * m0 + 0.0491 * s + 0.64 * 0.333 / 18 < 0 ∧
    -(0.04 * (s * ((1 + t / 2) / (1 - t / 2) ^ 3) + (m0 + s * t / 2) * ((2 + t / 2) / (1 - t / 2) ^ 4)))
      ≤ -(0.08 * m0 / (1 - t / 2) ^ 4) ∧
    ((Dd = 0.115 ∧ L = -0.62) ∨ (Dd = 0.115 ∧ 0 ≤ L) ∨ (Dd = 0.23 ∧ L = -0.81) ∨ (Dd = 0.23 ∧ 0 ≤ L) →
      -0.81 ≤ L →
      (0.46 - Dd) * (1.108 - L) / (4 * (1 - t / 2) ^ 3) ≤ 0.15 / (1 - t / 2) ^ 3) := by
  have hd : 0 < 1 - t / 2 := by linarith
  have hst := mul_nonneg hs h0
  refine ⟨?_, by linarith, ?_, ?_⟩
  · have a1 : L * β ≤ 0.64 * 0.333 := by
      have := mul_le_mul hL hβ (abs_nonneg _) (by norm_num)
      rw [← abs_mul] at this; exact (le_abs_self _).trans this
    have : L * β * k / 2 ≤ 0.64 * 0.333 / 18 := by rcases hk with rfl | rfl <;> linarith
    linarith
  · have e1 : 0 ≤ s * ((1 + t / 2) / (1 - t / 2) ^ 3) := by positivity
    have e2 : 2 * m0 / (1 - t / 2) ^ 4 ≤ (m0 + s * t / 2) * ((2 + t / 2) / (1 - t / 2) ^ 4) := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith
    have : 0.08 * m0 / (1 - t / 2) ^ 4 = 0.04 * (2 * m0 / (1 - t / 2) ^ 4) := by ring
    linarith
  · intro h hl
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have p : 0 < (1 - t / 2) ^ 3 := by positivity
    have : (0.46 - Dd) * (1.108 - L) ≤ 0.6 := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h⟩ <;> norm_num at * <;> linarith
    nlinarith

/-- `D = .115, .115, .23` in rows 2, 3, 7 -/
theorem D_values : (wt H - wt L) / 2 = 0.115 ∧ (wt F - wt L) / 2 = 0.23 := by norm_num [wt]

/-! ### The least entry of the table -/

/-- row 4, `m = 0`, `L ≤ 0`, on `a = 0`: `.0015925327619 + .018L + .052L²`, with its minimum at
`L = -.018/.104` -/
theorem least_entry (D : ℝ) : quad false L H H 0 0 D = 0.0015925327619 + 0.018 * D + 0.052 * D ^ 2 ∧
    quad false L H H 0 0 (-0.018 / 0.104) ≤ quad false L H H 0 0 D ∧
    ⌊quad false L H H 0 0 (-0.018 / 0.104) * 10 ^ 6⌋ = 34 := by
  have e (D : ℝ) : quad false L H H 0 0 D = 0.0015925327619 + 0.018 * D + 0.052 * D ^ 2 := by
    have g : Gm false L H H 0 D = 0 := by simp [Gm, interp, Gend]
    unfold quad Q22; rw [g]
    norm_num [ell, QQ, Qneg, kG, Bz, M0, sl, wt, price, D0, TT, AB, piB, RB]
    ring
  refine ⟨e D, ?_, ?_⟩
  · rw [e, e]; nlinarith [sq_nonneg (D + 0.018 / 0.104)]
  · rw [e, Int.floor_eq_iff]; norm_num

end KeplerHand.Ch2Printed
