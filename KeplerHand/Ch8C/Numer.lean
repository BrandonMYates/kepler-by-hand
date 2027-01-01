module

public import KeplerHand.Ch8C.Edge
public import KeplerHand.Numerics

/-! Chapter 8 (Hexagon.tex), Section 4: the scalar estimates.

* `two_bare`: "Two bare edges".
* `r6bd`, `r6dG_le_bd`, `bd_anti`: the upper bound for `∂_X G_X` and its monotonicity in `Y`.
* `bd_small`: "Only `x` bare, `x < .58`", the quintic in `X - .27`.
* `bd_strip`: the strip `.58 ≤ x ≤ .68`, `.78 ≤ h ≤ .869`.
* `Rf`, `Rf_mono`, `Rf_endpoint`: the function `R(x,h)` and its two monotonicities; `R8_eq` is (R8).
* `R_table`, `J_table`: the entries of the table for `y ≤ 0`; `R_pos`: the values of `R` for `y > 0`. -/

@[expose] public section

open Real
namespace KeplerHand.Hex
open Lab

/-! ### Two bare edges -/

/-- `2.44² (m-e) e > 2.356² (1-m) m⁴` -/
theorem two_bare_poly {m e : ℝ} (e0 : 0.185 ≤ e) (hm : 0.3969 ≤ m - e) (m1 : m < 1) :
    2.356 ^ 2 * ((1 - m) * m ^ 4) < 2.44 ^ 2 * ((m - e) * e) := by
  have h1 : 0.185 * (m - 0.185) ≤ (m - e) * e := by nlinarith
  have m0 : 0.5819 ≤ m := by linarith
  -- below `.61` bound `(1-m) m` by `1/4`; above, `(1-m) m⁴` is largest at `m = .8`
  rcases le_total m 0.61 with h | h
  · have : (1 - m) * m ^ 4 ≤ 0.25 * 0.61 ^ 3 := by
      have a : (1 - m) * m ≤ 0.25 := by nlinarith [sq_nonneg (m - 0.5)]
      have b : m ^ 3 ≤ 0.61 ^ 3 := by gcongr
      calc (1 - m) * m ^ 4 = (1 - m) * m * m ^ 3 := by ring
        _ ≤ _ := mul_le_mul a b (by positivity) (by norm_num)
    norm_num at this ⊢; linarith
  · have : (1 - m) * m ^ 4 ≤ 0.2 * 0.8 ^ 4 := by
      have : 0.2 * 0.8 ^ 4 - (1 - m) * m ^ 4 =
          (m - 0.8) ^ 2 * (m ^ 3 + 0.6 * m ^ 2 + 0.32 * m + 0.128) := by ring
      have : 0 ≤ (m - 0.8) ^ 2 * (m ^ 3 + 0.6 * m ^ 2 + 0.32 * m + 0.128) := by positivity
      linarith
    norm_num at this ⊢; linarith

/-- the summed curvature of two bare edges is positive -/
theorem two_bare {K K' h x y : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) (hK : 2.44 ≤ K) (hK' : 2.44 ≤ K')
    (x0 : 0 < x) (y0 : 0 < y) (Q1 : x + y < π / 2)
    (e0 : 0.185 ≤ (1 - h ^ 2) * sin (x + y) ^ 2) :
    0 < (K * h * sin (2 * x) / circS h x ^ 2 - 2.356 * cos (2 * x)) +
      (K' * h * sin (2 * y) / circS h y ^ 2 - 2.356 * cos (2 * y)) := by
  have h0 : 0 < h := by linarith
  have p0 : 0 < 1 - h ^ 2 := by nlinarith
  have sQ : 0 < sin (x + y) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have cQ : 0 < cos (x + y) := cos_pos_of_mem_Ioo ⟨by linarith, Q1⟩
  set e := (1 - h ^ 2) * sin (x + y) ^ 2 with he
  set m := h ^ 2 + e with hm
  have m1 : 1 - m = (1 - h ^ 2) * cos (x + y) ^ 2 := by rw [hm, he, cos_sq']; ring
  have m1' : m < 1 := by nlinarith [mul_pos p0 (pow_pos cQ 2)]
  have m0 : 0 < m := by nlinarith
  have key := two_bare_poly e0 (by rw [hm]; nlinarith : 0.3969 ≤ m - e) m1'
  -- `2.356 cot Q₀ < 2.44 h / m²`
  have cot : 2.356 * cos (x + y) * m ^ 2 < 2.44 * h * sin (x + y) := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    refine lt_of_mul_lt_mul_left ?_ p0.le
    calc (1 - h ^ 2) * (2.356 * cos (x + y) * m ^ 2) ^ 2 = 2.356 ^ 2 * ((1 - m) * m ^ 4) := by
          rw [m1]; ring
      _ < 2.44 ^ 2 * ((m - e) * e) := key
      _ = _ := by rw [show m - e = h ^ 2 by rw [hm]; ring, he]; ring
  have low {K s : ℝ} (hK : 2.44 ≤ K) (s0 : 0 < s) (s1 : s ≤ x + y) :
      2.44 * h / m ^ 2 * sin (2 * s) ≤ K * h * sin (2 * s) / circS h s ^ 2 := by
    have S := circS_pos h0 h1 s
    have ss : 0 < sin s := sin_pos_of_pos_of_lt_pi s0 (by linarith)
    have sle : sin s ≤ sin (x + y) := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) s1
    have Sm : circS h s ≤ m := by
      rw [hm, he]; unfold circS
      have : sin s ^ 2 ≤ sin (x + y) ^ 2 := by gcongr
      nlinarith
    have s2 : 0 < sin (2 * s) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [div_mul_eq_mul_div]
    have : 0 < K := by linarith
    gcongr
  have a := low hK x0 (by linarith)
  have b := low hK' y0 (by linarith)
  have d : 0 < cos (x - y) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have s2 : sin (2 * x) + sin (2 * y) = 2 * sin (x + y) * cos (x - y) := by
    have a := sin_add (x + y) (x - y)
    have b := sin_sub (x + y) (x - y)
    rw [show (x + y) + (x - y) = 2 * x by ring] at a
    rw [show (x + y) - (x - y) = 2 * y by ring] at b
    rw [a, b]; ring
  have c2 : cos (2 * x) + cos (2 * y) = 2 * cos (x + y) * cos (x - y) := by
    have a := cos_add (x + y) (x - y)
    have b := cos_sub (x + y) (x - y)
    rw [show (x + y) + (x - y) = 2 * x by ring] at a
    rw [show (x + y) - (x - y) = 2 * y by ring] at b
    rw [a, b]; ring
  have cot' : 2.356 * cos (x + y) < 2.44 * h / m ^ 2 * sin (x + y) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]; exact cot
  have := mul_lt_mul_of_pos_right cot' (mul_pos two_pos d)
  calc 0 < 2.44 * h / m ^ 2 * (sin (2 * x) + sin (2 * y))
          - 2.356 * (cos (2 * x) + cos (2 * y)) := by rw [s2, c2]; linarith
    _ ≤ _ := by linarith

/-! ### The bound for `∂_X G_X` -/

/-- the displayed upper bound for `∂_X G_X` -/
noncomputable def r6bd (X Y : ℝ) : ℝ :=
  -(1.22 * (0.5 + Y) / (1 + X) ^ 2) + (0.748 - 0.65 * Y) * (0.63 - Y) / (2 * (1 - X) ^ 2)
    - 0.679 * (X - 0.63 * Y - 0.006)

/-- "By the chord bound `J_y ≥ 2.24 + .65 Y`." -/
theorem chord_Jy {l Y : ℝ} (hl : 2.25 ≤ l) (Y0 : -0.044 ≤ Y) (Y1 : Y ≤ 0.37) :
    2.24 + 0.65 * Y ≤ l * (1 + Y) ^ (1 / 3 : ℝ) := by
  have s0 : 0 ≤ 1 + Y := by linarith
  have r0 := rpow_nonneg s0 (1 / 3 : ℝ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl r0)
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
  rw [mul_pow, cube_rpow s0]
  have : 0 ≤ (Y + 0.044) * (0.37 - Y) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg this (by linarith : (0 : ℝ) ≤ Y + 0.044)]

theorem r6dG_le_bd {K Jz Jy t X Y : ℝ} (T : TriDots t X Y) (hK : 2.44 ≤ K) (hz : Jz ≤ 2.988)
    (hy : 2.24 + 0.65 * Y ≤ Jy) (t0 : 0.5 ≤ t) (t1 : t ≤ 0.63) (X0 : 0.27 ≤ X)
    (Y0 : -0.044 ≤ Y) (Y1 : Y ≤ 0.37) : r6dG K Jz Jy 0.589 t X Y ≤ r6bd X Y := by
  have F := T.sqrt_pos
  have F1 : √(gramD t X Y) < 0.867 := by
    rw [sqrt_lt' (by norm_num)]
    have : gramD t X Y = (1 - t ^ 2) * (1 - X ^ 2) - (Y - t * X) ^ 2 := by unfold gramD; ring
    rw [this]
    nlinarith [sq_nonneg (Y - t * X), mul_nonneg (by nlinarith : 0 ≤ 1 - t ^ 2) (sq_nonneg X)]
  have u1 : 0 < 1 + X := by linarith
  have u2 : 0 < 1 - X := by linarith [T.hi₂]
  have a1 : 1.22 * (0.5 + Y) / (1 + X) ^ 2 ≤ K * (t + Y) / (2 * (1 + X) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 2 * (1.22 * (0.5 + Y)) ≤ K * (t + Y) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (1 + X))]
  have a2 : (Jz - Jy) * (t - Y) / (2 * (1 - X) ^ 2) ≤
      (0.748 - 0.65 * Y) * (0.63 - Y) / (2 * (1 - X) ^ 2) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc (Jz - Jy) * (t - Y) ≤ (0.748 - 0.65 * Y) * (t - Y) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have b1 : X - 0.63 * Y - 0.006 ≤ X - t * Y := by
    rcases le_total 0 Y with h | h <;> nlinarith
  have b0 : 0 < X - 0.63 * Y - 0.006 := by linarith
  have a3 : 0.679 * (X - 0.63 * Y - 0.006) ≤ 0.589 * ((X - t * Y) / √(gramD t X Y)) := by
    rw [mul_div_assoc', le_div_iff₀ F]
    calc 0.679 * (X - 0.63 * Y - 0.006) * √(gramD t X Y)
        ≤ 0.679 * (X - 0.63 * Y - 0.006) * 0.867 := by gcongr
      _ ≤ 0.589 * (X - 0.63 * Y - 0.006) := by linarith
      _ ≤ _ := by linarith
  unfold r6dG r6bd; linarith

/-- "The bound decreases with `Y` since `1.22/1.63² > .679(.63)`." -/
theorem bd_anti {X Y Y' : ℝ} (X0 : 0 ≤ X) (X1 : X ≤ 0.63) (h : Y' ≤ Y) (Y1 : Y ≤ 0.63) :
    r6bd X Y ≤ r6bd X Y' := by
  have u1 : 0 < 1 + X := by linarith
  have u2 : 0 < 1 - X := by linarith
  have a : 0.679 * 0.63 * (1 + X) ^ 2 ≤ 1.22 := by nlinarith
  have a1 : 0.679 * 0.63 * (Y - Y') ≤ 1.22 * (0.5 + Y) / (1 + X) ^ 2 -
      1.22 * (0.5 + Y') / (1 + X) ^ 2 := by
    rw [← sub_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right a (sub_nonneg.2 h)]
  have a2 : (0.748 - 0.65 * Y) * (0.63 - Y) / (2 * (1 - X) ^ 2) ≤
      (0.748 - 0.65 * Y') * (0.63 - Y') / (2 * (1 - X) ^ 2) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  unfold r6bd; linarith

/-- "Substitute `Y₀`, change sign and multiply by `(1-X²)²`": the quintic is positive. -/
theorem bd_small {X : ℝ} (X0 : 0.27 ≤ X) (X1 : X ≤ 0.63) : r6bd X (1 - 1.43 * (1 - X)) < 0 := by
  have u1 : 0 < 1 + X := by linarith
  have u2 : 0 < 1 - X := by linarith
  obtain ⟨u, rfl⟩ : ∃ u, X = 0.27 + u := ⟨X - 0.27, by ring⟩
  have w0 : 0 ≤ u := by linarith
  have w1 : u ≤ 0.36 := by linarith
  set Y := 1 - 1.43 * (1 - (0.27 + u)) with hY
  have id : r6bd (0.27 + u) Y * ((1 + (0.27 + u)) ^ 2 * (1 - (0.27 + u)) ^ 2) =
      -(1.22 * (0.5 + Y) * (1 - (0.27 + u)) ^ 2 -
        (0.748 - 0.65 * Y) * (0.63 - Y) * (1 + (0.27 + u)) ^ 2 / 2 +
        0.679 * ((0.27 + u) - 0.63 * Y - 0.006) *
          ((1 + (0.27 + u)) ^ 2 * (1 - (0.27 + u)) ^ 2)) := by
    unfold r6bd; field_simp; ring
  have low : 0.044 + 0.712 * u - 1.496 * u ^ 2 + 1.033 * u ^ 3 - 0.394 * u ^ 4 + 0.067 * u ^ 5 ≤
      1.22 * (0.5 + Y) * (1 - (0.27 + u)) ^ 2 -
        (0.748 - 0.65 * Y) * (0.63 - Y) * (1 + (0.27 + u)) ^ 2 / 2 +
        0.679 * ((0.27 + u) - 0.63 * Y - 0.006) *
          ((1 + (0.27 + u)) ^ 2 * (1 - (0.27 + u)) ^ 2) := by
    rw [← sub_nonneg, hY]
    ring_nf
    positivity
  have pos : 0 < 0.044 + 0.712 * u - 1.496 * u ^ 2 + 1.033 * u ^ 3 - 0.394 * u ^ 4
      + 0.067 * u ^ 5 := by
    have q1 : 0 ≤ u * (0.36 - u) := mul_nonneg w0 (by linarith)
    have q2 : 0 ≤ u ^ 3 * (0.36 - u) := mul_nonneg (by positivity) (by linarith)
    have q3 : 0 ≤ u ^ 5 := by positivity
    nlinarith [pow_nonneg w0 3]
  have : r6bd (0.27 + u) Y * ((1 + (0.27 + u)) ^ 2 * (1 - (0.27 + u)) ^ 2) < 0 := by
    rw [id]; linarith
  exact neg_of_mul_neg_left this (by positivity)

/-- The strip: "the positive term is below `.57`", "the two other terms sum to at most `-.61`". -/
theorem bd_strip {X Y : ℝ} (X0 : 0.27 ≤ X) (X1 : X ≤ 0.63) (Y0 : 0.216 ≤ Y) (Y1 : Y ≤ 0.37)
    (hY : 1 - 1.66 * (1 - X) ≤ Y) : r6bd X Y < 0 := by
  have u1 : 0 < 1 + X := by linarith
  have u2 : 0 < 1 - X := by linarith
  have pos : (0.748 - 0.65 * Y) * (0.63 - Y) / (2 * (1 - X) ^ 2) < 0.57 := by
    rw [div_lt_iff₀ (by positivity)]
    rcases le_total X 0.525 with h | h
    · have : (0.748 - 0.65 * Y) * (0.63 - Y) ≤ (0.748 - 0.65 * 0.216) * (0.63 - 0.216) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      nlinarith
    · have : (0.748 - 0.65 * Y) * (0.63 - Y) ≤
          (0.098 + 1.079 * (1 - X)) * (1.66 * (1 - X) - 0.37) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      nlinarith
  have oth : 0.61 < 1.22 * (0.5 + Y) / (1 + X) ^ 2 + 0.679 * (X - 0.63 * Y - 0.006) := by
    have a : 0.679 * 0.63 * (1 + X) ^ 2 ≤ 1.22 := by nlinarith
    have a1 : 1.22 * 0.716 / (1 + X) ^ 2 + 0.679 * 0.63 * (Y - 0.216) ≤
        1.22 * (0.5 + Y) / (1 + X) ^ 2 := by
      rw [← sub_nonneg]
      have : 1.22 * (0.5 + Y) / (1 + X) ^ 2 - (1.22 * 0.716 / (1 + X) ^ 2
          + 0.679 * 0.63 * (Y - 0.216)) =
          (Y - 0.216) * (1.22 - 0.679 * 0.63 * (1 + X) ^ 2) / (1 + X) ^ 2 := by
        field_simp; ring
      rw [this]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    -- the tangent of `1/(1+X)²` at `X = .37`
    have a2 : (3 * 1.37 - 2 * (1 + X)) / 1.37 ^ 3 ≤ 1 / (1 + X) ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (1 + X) + 1.37) (sq_nonneg (X - 0.37))]
    have a3 : 1.22 * 0.716 / (1 + X) ^ 2 = 1.22 * 0.716 * (1 / (1 + X) ^ 2) := by ring
    rw [a3] at a1
    norm_num at a2 a1 ⊢
    linarith
  unfold r6bd; linarith

/-! ### The function `R(x,h)`, in terms of `v = tan x` -/

noncomputable def Rf (h v : ℝ) : ℝ := 2.44 * h * v * (1 + v ^ 2) ^ 2 / (h ^ 2 + v ^ 2) ^ 2

theorem Rf_tan {h x : ℝ} (c : 0 < cos x) :
    Rf h (tan x) = 2.44 * h * tan x / circS h x ^ 2 := by
  have e : circS h x = cos x ^ 2 * (h ^ 2 + tan x ^ 2) := by
    rw [circS_eq, tan_eq_sin_div_cos]; field_simp
  have e2 : 1 + tan x ^ 2 = 1 / cos x ^ 2 := by
    rw [tan_eq_sin_div_cos]; field_simp; linarith [sin_sq_add_cos_sq x]
  rw [e, Rf, e2]; field_simp

/-- (R8), the part of the bare edge -/
theorem R8_eq {h x : ℝ} (c : 0 < cos x) :
    2.44 * h * sin (2 * x) / circS h x ^ 2 - 2.356 * cos (2 * x) =
      2 * cos x ^ 2 * (Rf h (tan x) - 2.356) + 2.356 := by
  rw [Rf_tan c, sin_two_mul, cos_two_mul, tan_eq_sin_div_cos]; field_simp; ring

/-- "The function `R` increases in `x`." -/
theorem Rf_mono {h v w : ℝ} (hh : 0.63 ≤ h) (v0 : 0 < v) (vw : v ≤ w) : Rf h v ≤ Rf h w := by
  have h0 : 0 < h := by linarith
  have d (x : ℝ) : HasDerivAt (Rf h) (2.44 * h * (1 + x ^ 2) *
      (h ^ 2 + (5 * h ^ 2 - 3) * x ^ 2 + x ^ 4) / (h ^ 2 + x ^ 2) ^ 3) x := by
    have i := hasDerivAt_id x
    have n := (i.const_mul (2.44 * h)).mul (((i.pow 2).const_add 1).pow 2)
    have q := ((i.pow 2).const_add (h ^ 2)).pow 2
    have q0 : (h ^ 2 + x ^ 2) ≠ 0 := by positivity
    refine (n.div q (by simpa using q0)).congr_deriv ?_
    simp only [id, Pi.mul_apply, Pi.pow_apply]
    norm_num only [Nat.cast_ofNat, pow_one]
    field_simp
    ring
  refine monotone_of_hasDerivAt_nonneg d (fun x => ?_) vw
  have : 0 ≤ h ^ 2 + (5 * h ^ 2 - 3) * x ^ 2 + x ^ 4 := by
    have h2 : 0.3969 ≤ h ^ 2 := by nlinarith
    nlinarith [sq_nonneg (x ^ 2 - 0.50775), mul_nonneg (sub_nonneg.2 h2) (sq_nonneg x)]
  show 0 ≤ _
  positivity

/-- "At fixed `x` its minimum in `h` on an interval is at an endpoint." -/
theorem Rf_endpoint {h h₁ h₂ v c : ℝ} (h0 : 0 < h₁) (a : h₁ ≤ h) (b : h ≤ h₂)
    (c0 : 0 ≤ c) (e₁ : c ≤ Rf h₁ v) (e₂ : c ≤ Rf h₂ v) : c ≤ Rf h v := by
  have g (k : ℝ) (k0 : 0 < k) : c ≤ Rf k v ↔
      c * (k ^ 2 + v ^ 2) ^ 2 ≤ 2.44 * k * v * (1 + v ^ 2) ^ 2 := by
    rw [Rf, le_div_iff₀ (by positivity)]
  rw [g _ (by linarith)] at e₁ e₂ ⊢
  rcases eq_or_lt_of_le (a.trans b) with e | l
  · obtain rfl : h = h₁ := by linarith
    exact e₁
  set A := 2.44 * v * (1 + v ^ 2) ^ 2
  -- `(k² + v²)²` is convex in `k`
  have cv : (h₂ - h₁) * (h ^ 2 + v ^ 2) ^ 2 ≤
      (h₂ - h) * (h₁ ^ 2 + v ^ 2) ^ 2 + (h - h₁) * (h₂ ^ 2 + v ^ 2) ^ 2 := by
    have : (h₂ - h) * (h₁ ^ 2 + v ^ 2) ^ 2 + (h - h₁) * (h₂ ^ 2 + v ^ 2) ^ 2 -
        (h₂ - h₁) * (h ^ 2 + v ^ 2) ^ 2 = (h - h₁) * (h₂ - h) * (h₂ - h₁) *
        (h₁ ^ 2 + h ^ 2 + h₂ ^ 2 + h₁ * h + h * h₂ + h₁ * h₂ + 2 * v ^ 2) := by ring
    have : 0 ≤ (h - h₁) * (h₂ - h) * (h₂ - h₁) *
        (h₁ ^ 2 + h ^ 2 + h₂ ^ 2 + h₁ * h + h * h₂ + h₁ * h₂ + 2 * v ^ 2) := by
      have h3 : 0 < h := by linarith
      have h4 : 0 < h₂ := by linarith
      exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
        (by positivity)
    linarith
  have l' := sub_pos.2 l
  refine le_of_mul_le_mul_left ?_ l'
  have m1 := mul_le_mul_of_nonneg_left e₁ (by linarith : 0 ≤ h₂ - h)
  have m2 := mul_le_mul_of_nonneg_left e₂ (by linarith : 0 ≤ h - h₁)
  have m3 := mul_le_mul_of_nonneg_left cv c0
  nlinarith

/-- both monotonicities together -/
theorem Rf_ge {h h₁ h₂ v v' c : ℝ} (h0 : 0.63 ≤ h₁) (a : h₁ ≤ h) (b : h ≤ h₂) (v0 : 0 < v)
    (vv : v ≤ v') (c0 : 0 ≤ c) (e₁ : c ≤ Rf h₁ v) (e₂ : c ≤ Rf h₂ v) : c ≤ Rf h v' :=
  (Rf_endpoint (by linarith) a b c0 e₁ e₂).trans (Rf_mono (by linarith) v0 vv)

theorem tan_ge {v x₀ x : ℝ} (e : v ≤ tan x₀) (x0 : 0 ≤ x₀) (h : x₀ ≤ x) (x1 : x < π / 2) :
    v ≤ tan x := by
  rcases h.eq_or_lt with rfl | h
  · exact e
  · exact e.trans (tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [pi_pos]) x1 h).le

/-- The column `R >` of the table. -/
theorem R_table {h x : ℝ} (hh : 0.63 ≤ h) (x1 : x < π / 2) :
    (h ≤ 0.75 → 0.586 ≤ x → 2.50 ≤ Rf h (tan x)) ∧
    (0.75 ≤ h → h ≤ 0.795 → 0.707 ≤ x → 2.65 ≤ Rf h (tan x)) ∧
    (h ≤ 0.795 → 0.726 ≤ x → 2.72 ≤ Rf h (tan x)) ∧
    (h ≤ 0.70 → 0.866 ≤ x → 3.23 ≤ Rf h (tan x)) := by
  refine ⟨fun h2 hx => ?_, fun h1 h2 hx => ?_, fun h2 hx => ?_, fun h2 hx => ?_⟩
  · exact Rf_ge le_rfl hh h2 (v := 0.6637) (by norm_num)
      (tan_ge (by num_bound) (by norm_num) hx x1) (by norm_num) (by num_bound) (by num_bound)
  · exact Rf_ge (by norm_num) h1 h2 (v := 0.8543) (by norm_num)
      (tan_ge (by num_bound) (by norm_num) hx x1) (by norm_num) (by num_bound) (by num_bound)
  · exact Rf_ge le_rfl hh h2 (v := 0.8877) (by norm_num)
      (tan_ge (by num_bound) (by norm_num) hx x1) (by norm_num) (by num_bound) (by num_bound)
  · exact Rf_ge le_rfl hh h2 (v := 1.1757) (by norm_num)
      (tan_ge (by num_bound) (by norm_num) hx x1) (by norm_num) (by num_bound) (by num_bound)

/-- `R(.58,.63) > 3`, `R(.58,.78) > 2.36`, `R(.68,.869) > 2.36`, as they are used for `y > 0`. -/
theorem R_pos {h x : ℝ} (hh : 0.63 ≤ h) (h2 : h ≤ 0.869) (hx : 0.58 ≤ x) (x1 : x < π / 2) :
    2.36 ≤ Rf h (tan x) ∨ (x < 0.68 ∧ 0.78 < h) := by
  rcases le_or_gt h 0.78 with h3 | h3
  · left
    exact Rf_ge le_rfl hh h3 (v := 0.6551) (by norm_num)
      (tan_ge (by num_bound) (by norm_num) hx x1) (by norm_num) (by num_bound) (by num_bound)
  rcases lt_or_ge x 0.68 with h4 | h4
  · exact .inr ⟨h4, h3⟩
  · left
    exact Rf_ge le_rfl hh h2 (v := 0.8086) (by norm_num)
      (tan_ge (by num_bound) (by norm_num) h4 x1) (by norm_num) (by num_bound) (by num_bound)

/-- The column `|J(y)|/h <` of the table (`J` is `curvJ (1/3) / (1-h²)`). -/
theorem J_table {h s : ℝ} (hh : 0.63 ≤ h) (h1 : h < 1) (s0 : 0 ≤ s) :
    (s ≤ 0.14 → curvJ (1 / 3) h s ≤ 0.025 * (h * (1 - h ^ 2))) ∧
    (s ≤ 0.28 → curvJ (1 / 3) h s ≤ 0.161 * (h * (1 - h ^ 2))) ∧
    (s ≤ 0.398 → curvJ (1 / 3) h s ≤ 0.375 * (h * (1 - h ^ 2))) := by
  have p0 : 0 < h * (1 - h ^ 2) := mul_pos (by linarith) (by nlinarith)
  have g {s₀ c : ℝ} (hs : s ≤ s₀) (hs' : s₀ < 1) (n : curvJ (1 / 3) 0.63 s₀ ≤ c * (0.63 * 0.6031)) :
      curvJ (1 / 3) h s ≤ c * (h * (1 - h ^ 2)) := by
    have π3 := pi_gt_three
    rw [← div_le_iff₀ p0]
    refine (curvJ_third_div_anti le_rfl hh h1 s0 (by linarith)).trans ?_
    rw [div_le_iff₀ (by norm_num)]
    have : curvJ (1 / 3) 0.63 s ≤ curvJ (1 / 3) 0.63 s₀ :=
      (curvJ_third_strictMono le_rfl (by norm_num)).monotoneOn ⟨s0, by linarith⟩
        ⟨by linarith, by linarith⟩ hs
    refine (this.trans n).trans (le_of_eq (by norm_num))
  exact ⟨fun h => g h (by norm_num) (by num_bound), fun h => g h (by norm_num) (by num_bound),
    fun h => g h (by norm_num) (by num_bound)⟩

end KeplerHand.Hex
