module

public import KeplerHand.Ch2C.Bound17

/-! Chapter 2, section 7, "First separate `a`": formulas (19) and (20). -/

@[expose] public section

namespace KeplerHand.Ch2C
open KeplerHand.Ch2 Lab

lemma sl_mem (l : Lab) : 0 ≤ sl l ∧ sl l ≤ 0.46 := by cases l <;> norm_num [sl]

/-- `j(z) = 1.075 + .64(.39 - z)` -/
noncomputable def jz (z : ℝ) : ℝ := 1.075 + 0.64 * (0.39 - z)

lemma ff_lin {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 0.39) : 0 ≤ ff t ∧ ff t ≤ RB * t := by
  unfold ff RB
  constructor
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), pow_nonneg h0 3]
  · nlinarith [mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]

/-- `(f(a)+f(y)-f(x))/(ay) ≥ .3928 - .309z + 2.2 f'(z) ≥ j(z)`, `z = a+y` -/
lemma ff_split {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (hz : a + y ≤ 0.39) :
    jz (a + y) * (a * y) ≤ ff a + ff y - ff (a + y - 2.2 * a * y) := by
  have hay := mul_nonneg ha hy
  set z := a + y with hzd
  have hz0 : 0 ≤ z := add_nonneg ha hy
  -- concavity of `f`: `f(x) ≤ f(z) - f'(z)(z - x)`
  have x0 : 0 ≤ z - 2.2 * a * y := by nlinarith
  have conc : ff (z - 2.2 * a * y) ≤ ff z - (RB - 0.3928 * z + 0.309 * z ^ 2) * (2.2 * a * y) := by
    have e : ff z - (RB - 0.3928 * z + 0.309 * z ^ 2) * (2.2 * a * y) - ff (z - 2.2 * a * y) =
        (2.2 * a * y) ^ 2 * (0.1964 - 0.103 * (2 * z + (z - 2.2 * a * y))) := by unfold ff; ring
    have : 0 ≤ (2.2 * a * y) ^ 2 * (0.1964 - 0.103 * (2 * z + (z - 2.2 * a * y))) :=
      mul_nonneg (sq_nonneg _) (by nlinarith)
    linarith
  have s : ff a + ff y - ff z = (0.3928 - 0.309 * z) * (a * y) := by rw [hzd]; unfold ff; ring
  -- the convex quadratic, by value and slope at `.39`
  have q : jz z ≤ 0.3928 - 0.309 * z + 2.2 * (RB - 0.3928 * z + 0.309 * z ^ 2) := by
    unfold jz RB; nlinarith [sq_nonneg (z - 0.39)]
  nlinarith [mul_le_mul_of_nonneg_right q hay]

lemma qr_bounds {b c : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 0.26) (hc : 0 ≤ c) (hc1 : c ≤ 0.26) :
    |qr b c| ≤ 0.15 ∧ |qr b c| ≤ 1.15 * ((b + c) / 2) := by
  have hd : 0 < 2 - b - c := by linarith
  unfold qr
  rw [abs_div, abs_of_pos hd]
  constructor <;> rw [div_le_iff₀ hd] <;> rcases abs_cases (b - c) with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rw [h] <;> nlinarith [mul_nonneg hb hc, mul_nonneg hb (sub_nonneg.2 hb1),
      mul_nonneg hc (sub_nonneg.2 hc1)]

lemma qr_sq {b c : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 0.26) (hc : 0 ≤ c) (hc1 : c ≤ 0.26) :
    qr b c ^ 2 ≤ 0.1725 * ((b + c) / 2) := by
  obtain ⟨h1, h2⟩ := qr_bounds hb hb1 hc hc1
  rw [← sq_abs]; nlinarith [abs_nonneg (qr b c)]

/-- (19), first form: with `M = M₀ + sa + S`, `S = m y`, `0 ≤ s, m ≤ .46` -/
lemma eq19 {m0 s S a y q2 : ℝ} (hm : 2 ≤ m0) (hs : 0 ≤ s) (hs1 : s ≤ 0.46) (hS : 0 ≤ S)
    (hS1 : S ≤ 0.46 * y) (ha : 0 ≤ a) (ha1 : a ≤ 0.26) (hy : 0 ≤ y) (hz : a + y ≤ 0.39)
    (hq : q2 ≤ 0.1725 * y) :
    (jz (a + y) * (m0 + 0.46 * (a + y)) - 0.92 * RB - 0.16 * 0.1725 * 0.46) * (a * y) ≤
      (m0 + s * a) * ff a + (m0 + S) * (ff y + 0.16 * q2)
        - (m0 + s * a + S) * (ff (a + y - 2.2 * a * y) + 0.16 * q2) := by
  have h1 := ff_split ha hy hz
  have hay := mul_nonneg ha hy
  have fa := ff_lin ha (by linarith : a ≤ 0.39)
  have fy := ff_lin hy (by linarith : y ≤ 0.39)
  have hj : 0 < jz (a + y) := by unfold jz; linarith
  have hj2 : 0.26 * jz (a + y) ≤ RB := by unfold jz RB; linarith
  have M : 0 ≤ m0 + s * a + S := by have := mul_nonneg hs ha; linarith
  have k1 := mul_le_mul_of_nonneg_left h1 M
  have k2 := mul_le_mul_of_nonneg_left fa.2 hS
  have k3 := mul_le_mul_of_nonneg_left fy.2 (mul_nonneg hs ha)
  have k4 := mul_le_mul_of_nonneg_left hq (mul_nonneg hs ha)
  -- raising both slopes to `.46` only lowers the bound
  have k5 : 0 ≤ (0.46 - s) * (a * y) * (RB + 0.16 * 0.1725 - a * jz (a + y)) :=
    mul_nonneg (mul_nonneg (by linarith) hay) (by nlinarith)
  have hyj : y * jz (a + y) ≤ RB := by unfold jz RB; nlinarith
  have k6 : 0 ≤ (0.46 * y - S) * a * (RB - y * jz (a + y)) :=
    mul_nonneg (mul_nonneg (by linarith) ha) (by linarith)
  linarith

/-- (19), the three constants, by concavity at `z = 0, .39` -/
lemma eq19_num {m0 z v : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 0.39)
    (hv : (m0 = 2 ∧ v = 1.89) ∨ (m0 = 2.115 ∧ v = 2.02) ∨ (m0 = 2.23 ∧ v = 2.14)) :
    v < jz z * (m0 + 0.46 * z) - 0.92 * RB - 0.16 * 0.1725 * 0.46 := by
  unfold jz RB
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith [mul_nonneg hz (sub_nonneg.2 hz1)]
end KeplerHand.Ch2C
