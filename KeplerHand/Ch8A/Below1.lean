module

public import KeplerHand.Ch3B.Motion

/-! Chapter 8, Section 2, "Below the switch", part 1. Formula (12) of Chapter 2 for the cube root,
with the constant `C = .120` of the table "Quadratic gain" (Chapter 2, Section 6), for `|b| ≤ .589`.
Here `b = b_i`, `r` is the parameter `rr`, `A = Ar r b`, `L = -b - A`, `x = ((1+t)/(1+v))^{1/3}`. -/

@[expose] public section

open Real
namespace KeplerHand.Hex
open Supported

theorem root3_ge {z x : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 0.26) (hx : 0 ≤ x)
    (h : x ^ 3 = 1 + 2 * z ^ 2 + 2 * z * √(1 + z ^ 2)) :
    1 + 2 * z / 3 + 2 * z ^ 2 / 9 - z ^ 3 / 9 ≤ x := by
  have hs := sqrt_one_add_sq_ge (z := z) (by nlinarith)
  apply le_of_not_gt; intro hlt
  have h3 : x ^ 3 < (1 + 2 * z / 3 + 2 * z ^ 2 / 9 - z ^ 3 / 9) ^ 3 := by gcongr
  have h4 : 2 * z * (1 + z ^ 2 / 2 - z ^ 4 / 8) ≤ 2 * z * √(1 + z ^ 2) := by gcongr
  have z3 := pow_nonneg h0 3
  have e : (1 + 2 * z / 3 + 2 * z ^ 2 / 9 - z ^ 3 / 9) ^ 3 ≤
      1 + 2 * z + 2 * z ^ 2 + z ^ 3 - z ^ 5 / 4 := by
    have a4 := pow_nonneg h0 4
    have a5 := pow_nonneg h0 5
    have a6 := pow_nonneg h0 6
    have a7 := pow_nonneg h0 7
    have a8 := pow_nonneg h0 8
    have b4 : z ^ 4 ≤ 0.26 * z ^ 3 := by nlinarith
    have b5 : z ^ 5 ≤ 0.26 * z ^ 4 := by nlinarith
    have b6 : z ^ 6 ≤ 0.26 * z ^ 5 := by nlinarith
    have b9 : 0 ≤ z ^ 9 := pow_nonneg h0 9
    nlinarith
  nlinarith

theorem root3_le {z x : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 0.26)
    (h : x ^ 3 = 1 + 2 * z ^ 2 - 2 * z * √(1 + z ^ 2)) :
    x ≤ 1 - 2 * z / 3 + 2 * z ^ 2 / 9 + z ^ 3 / 9 := by
  have hs := sqrt_one_add_sq_ge (z := z) (by nlinarith)
  apply le_of_not_gt; intro hlt
  have z2 := pow_nonneg h0 2
  have z3 := pow_nonneg h0 3
  have hp : 0 ≤ 1 - 2 * z / 3 + 2 * z ^ 2 / 9 + z ^ 3 / 9 := by nlinarith
  have h3 : (1 - 2 * z / 3 + 2 * z ^ 2 / 9 + z ^ 3 / 9) ^ 3 < x ^ 3 := by gcongr
  have h4 : 2 * z * (1 + z ^ 2 / 2 - z ^ 4 / 8) ≤ 2 * z * √(1 + z ^ 2) := by gcongr
  have e : 1 - 2 * z + 2 * z ^ 2 - z ^ 3 + z ^ 5 / 4 ≤
      (1 - 2 * z / 3 + 2 * z ^ 2 / 9 + z ^ 3 / 9) ^ 3 := by
    have a4 := pow_nonneg h0 4
    have a5 := pow_nonneg h0 5
    have a6 := pow_nonneg h0 6
    have a7 := pow_nonneg h0 7
    have a8 := pow_nonneg h0 8
    have a9 := pow_nonneg h0 9
    have b4 : z ^ 4 ≤ 0.26 * z ^ 3 := by nlinarith
    have b5 : z ^ 5 ≤ 0.26 * z ^ 4 := by nlinarith
    have b6 : z ^ 6 ≤ 0.26 * z ^ 5 := by nlinarith
    have b7 : z ^ 7 ≤ 0.26 * z ^ 6 := by nlinarith
    nlinarith
  nlinarith

set_option maxHeartbeats 1000000 in
/-- `(12)` with `ν = 2/3` and `C = .120`: `J/W^{1/3} = x b + L ≥ .12 r L²`. -/
theorem gain12 {r b x : ℝ} (hr : 0 ≤ r) (hr2 : r ^ 2 ≤ 1 / 8) (hb : |b| ≤ 0.589) (hx : 0 ≤ x)
    (h : x ^ 3 = 1 + 2 * (r * sin b) ^ 2 + 2 * (r * sin b) * √(1 + (r * sin b) ^ 2)) :
    0.12 * r * (-b - Ar r b) ^ 2 ≤ x * b + (-b - Ar r b) := by
  have hr3 : r ≤ 0.3536 := by nlinarith
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  rcases le_total 0 b with h0 | h0
  · -- `b ≥ 0`
    have hA := Ar_le hr hr2 h0 (by linarith)
    have hA0 := Ar_nonneg hr h0 (by linarith)
    have hc := one_sub_cos_le h0 (by linarith)
    have hc2 := one_sub_sq_div_two_le_cos (x := b)
    have hs := sin_ge5 h0
    have hs' := sin_le h0
    have hs0 : 0 ≤ sin b := sin_nn (s := b) (by linarith) ⟨h0, le_rfl⟩
    have hz0 : 0 ≤ r * sin b := by positivity
    have hz1 : r * sin b ≤ 0.26 := by nlinarith
    have hq := root3_ge hz0 hz1 hx h
    generalize Ar r b = A at *
    generalize sin b = σ at *
    generalize cos b = κ at *
    have hu : r * b ≤ 0.2083 := by nlinarith
    have hu0 : 0 ≤ r * b := by positivity
    have e1 : A ≤ r * b ^ 2 / 2 := by
      have : 0 ≤ b * (r * σ) ^ 3 / 9 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 - κ ≤ b ^ 2 / 2) hr]
    have e2 : b * (2 * (r * σ) / 3 + 2 * (r * σ) ^ 2 / 9 - (r * σ) ^ 3 / 9) ≤ b * (x - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) h0
    have e3 : r * (1 - κ) ≤ r * (b * σ * (1 / 2 + 0.045 * b ^ 2)) := by gcongr
    have low : r * b * σ * (1 / 6 - 0.045 * b ^ 2 + 2 * r * σ / 9) ≤ x * b + (-b - A) := by
      nlinarith
    refine le_trans ?_ low
    have sq : (-b - A) ^ 2 ≤ (b * (1 + r * b / 2)) ^ 2 := by
      have : (-b - A) ^ 2 = (b + A) ^ 2 := by ring
      rw [this]; gcongr; nlinarith
    have w1 : b ^ 2 ≤ 0.347 := by nlinarith
    have k : 0.12 * (b * (1 + r * b / 2) ^ 2) ≤ σ * (1 / 6 - 0.045 * b ^ 2 + 2 * r * σ / 9) := by
      have m1 : 0.942 * b ≤ σ := by nlinarith
      have m2 : 0.942 * b * (0.151 + 0.2 * (r * b)) ≤
          σ * (1 / 6 - 0.045 * b ^ 2 + 2 * r * σ / 9) := by
        refine mul_le_mul m1 ?_ (by positivity) hs0
        nlinarith [mul_le_mul_of_nonneg_left m1 hr]
      refine le_trans ?_ m2
      have : 0.12 * (1 + r * b / 2) ^ 2 ≤ 0.942 * (0.151 + 0.2 * (r * b)) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this h0]
    calc 0.12 * r * (-b - A) ^ 2 ≤ 0.12 * r * (b * (1 + r * b / 2)) ^ 2 := by gcongr
      _ = r * b * (0.12 * (b * (1 + r * b / 2) ^ 2)) := by ring
      _ ≤ r * b * (σ * (1 / 6 - 0.045 * b ^ 2 + 2 * r * σ / 9)) := by gcongr
      _ = _ := by ring
  · -- `b ≤ 0`
    obtain ⟨s, rfl⟩ : ∃ s, b = -s := ⟨-b, by ring⟩
    have h0 : 0 ≤ s := by linarith
    have hs1 : s ≤ 0.589 := by linarith
    rw [Ar_neg]
    rw [sin_neg] at h
    have hA := Ar_le hr hr2 h0 (by linarith)
    have hA0 := le_Ar hr hr2 h0 (by linarith)
    have hc := one_sub_cos_le h0 (by linarith)
    have hc2 := one_sub_sq_div_two_le_cos (x := s)
    have hs := sin_ge5 h0
    have hs' := sin_le h0
    have hs0 : 0 ≤ sin s := sin_nn (s := s) (by linarith) ⟨h0, le_rfl⟩
    have hz0 : 0 ≤ r * sin s := by positivity
    have hz1 : r * sin s ≤ 0.26 := by nlinarith
    have hq := root3_le (x := x) hz0 hz1 (by
      rw [h, show (r * -sin s) ^ 2 = (r * sin s) ^ 2 by ring]; ring)
    generalize Ar r s = A at *
    generalize sin s = σ at *
    generalize cos s = κ at *
    have hw : s ^ 2 ≤ 0.347 := by nlinarith
    have hu : r * s ≤ 0.2083 := by nlinarith
    have hu0 : 0 ≤ r * s := by positivity
    have e1 : A ≤ s := by
      have : 0 ≤ s * (r * σ) ^ 3 / 9 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 - κ ≤ s ^ 2 / 2) hr]
    have e2 : s * (2 * (r * σ) / 3 - 2 * (r * σ) ^ 2 / 9 - (r * σ) ^ 3 / 9) ≤ s * (1 - x) :=
      mul_le_mul_of_nonneg_left (by linarith) h0
    have e3 : r * (1 - κ) ≤ r * (s * σ * (1 / 2 + 0.045 * s ^ 2)) := by gcongr
    have low : r * s * σ * (1 / 6 - 0.045 * s ^ 2 - 2 * r * σ / 9) ≤ x * -s + (- -s - A) := by
      nlinarith
    refine le_trans ?_ low
    set μ := 1 - s ^ 2 / 6 with hμ
    have m1 : s * μ ≤ σ := by rw [hμ]; linarith
    have hμ0 : 0.942 ≤ μ := by rw [hμ]; linarith
    have hμ1 : μ ≤ 1 := by rw [hμ]; nlinarith
    set u := r * s * μ with hu'
    have uσ : u ≤ r * σ := by rw [hu']; nlinarith [mul_le_mul_of_nonneg_left m1 hr]
    have u0 : 0 ≤ u := by positivity
    have u1 : u ≤ 0.2083 := by rw [hu']; nlinarith
    have sq : (- -s - A) ^ 2 ≤ (s * (1 - u / 2)) ^ 2 := by
      have : 0 ≤ - -s - A := by linarith
      gcongr
      nlinarith
    -- `σ (c - 2rσ/9)` increases in `σ`
    have inc : s * μ * (1 / 6 - 0.045 * s ^ 2 - 2 * u / 9) ≤
        σ * (1 / 6 - 0.045 * s ^ 2 - 2 * r * σ / 9) := by
      have : σ * (1 / 6 - 0.045 * s ^ 2 - 2 * r * σ / 9)
          - s * μ * (1 / 6 - 0.045 * s ^ 2 - 2 * u / 9) =
          (σ - s * μ) * (1 / 6 - 0.045 * s ^ 2 - 2 * (r * σ + u) / 9) := by rw [hu']; ring
      have h2 : r * σ ≤ 0.2083 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 m1)
        (by linarith : 0 ≤ 1 / 6 - 0.045 * s ^ 2 - 2 * (r * σ + u) / 9)]
    have k : 0.12 * (1 - u / 2) ^ 2 ≤ μ * (1 / 6 - 0.045 * s ^ 2 - 2 * u / 9) := by
      have us : u ≤ 0.3536 * s * μ := by rw [hu']; gcongr
      have s1 : s ≤ (s ^ 2 / 0.589 + 0.589) / 2 := by
        linear_combination (1 / 1.178) * sq_nonneg (s - 0.589)
      have us' : 0.3536 * s * μ ≤ 0.3536 * s * 1 := by gcongr
      have us2 : u ≤ 0.3536 * (s ^ 2 / 0.589 + 0.589) / 2 := by linarith
      have uu : u ^ 2 ≤ 0.2083 * u := by nlinarith
      have hμu : μ * u ≤ u := by nlinarith
      rw [show μ * (1 / 6 - 0.045 * s ^ 2 - 2 * u / 9) =
        μ * (1 / 6 - 0.045 * s ^ 2) - 2 / 9 * (μ * u) by ring]
      have e5 : (1 - s ^ 2 / 6) * (1 / 6 - 0.045 * s ^ 2) = μ * (1 / 6 - 0.045 * s ^ 2) := by
        rw [hμ]
      have e6 : μ * u = u - s ^ 2 / 6 * u := by rw [hμ]; ring
      rw [← e5, e6]
      nlinarith [sq_nonneg (s ^ 2), mul_nonneg (sq_nonneg s) u0,
        mul_nonneg (sub_nonneg.2 hw) (sub_nonneg.2 us2), mul_nonneg (sub_nonneg.2 hw) u0]
    calc 0.12 * r * (- -s - A) ^ 2 ≤ 0.12 * r * (s * (1 - u / 2)) ^ 2 := by gcongr
      _ = r * s * (s * (0.12 * (1 - u / 2) ^ 2)) := by ring
      _ ≤ r * s * (s * (μ * (1 / 6 - 0.045 * s ^ 2 - 2 * u / 9))) := by gcongr
      _ = r * s * (s * μ * (1 / 6 - 0.045 * s ^ 2 - 2 * u / 9)) := by ring
      _ ≤ r * s * (σ * (1 / 6 - 0.045 * s ^ 2 - 2 * r * σ / 9)) := by gcongr
      _ = _ := by ring

end KeplerHand.Hex
