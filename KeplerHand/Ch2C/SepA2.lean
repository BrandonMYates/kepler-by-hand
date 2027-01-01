module

public import KeplerHand.Ch2C.SepA

/-! Chapter 2, section 7: (20), the skew term, and the end of "First separate `a`". -/

@[expose] public section

namespace KeplerHand.Ch2C
open KeplerHand.Ch2 Lab

/-- the difference between the groups `a` and `(b,c)`, not divided by `ay` -/
noncomputable def DA (G : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) : ℝ := G a b c - G a 0 0 - G 0 b c + G 0 0 0

/-- (20), `p = 0`: `H = 2k + 2.2(1/3 - k(z+x))` lies in `[.56, .956]` -/
lemma eq20_zero {k B0 β a y : ℝ} (hk : k = 0.093 ∨ k = 1/9) (ha : 0 ≤ a) (hy : 0 ≤ y)
    (hz : a + y ≤ 0.39) (hB0 : 1.81 ≤ B0 + β) (hB1 : B0 + β ≤ 2.13)
    (hβ0 : -0.368 * y ≤ β) (hβ1 : β ≤ 0.665 * y) :
    let g : ℝ → ℝ := fun w => w / 3 - k * w ^ 2
    let N := B0 * (1 + g a) + (B0 + β) * (1 + g y) - (B0 + β) * (1 + g (a + y - 2.2 * a * y)) - B0
    0 ≤ N ∧ N ≤ 2.16 * (a * y) := by
  intro g N
  have hay := mul_nonneg ha hy
  set H := 2 * k + 2.2 * (1/3 - k * ((a + y) + (a + y - 2.2 * a * y))) with hH
  have e : N = (B0 + β) * (H * (a * y)) - β * a * (1/3 - k * a) := by
    simp only [N, g, hH]; ring
  have hxz : 0 ≤ (a + y) + (a + y - 2.2 * a * y) ∧ (a + y) + (a + y - 2.2 * a * y) ≤ 0.78 := by
    constructor <;> nlinarith
  have H0 : 0.56 ≤ H := by rw [hH]; rcases hk with rfl | rfl <;> linarith [hxz.2]
  have H1 : H ≤ 0.956 := by rw [hH]; rcases hk with rfl | rfl <;> linarith [hxz.1]
  have g0 : 0 ≤ 1/3 - k * a := by rcases hk with rfl | rfl <;> linarith
  have g1 : 1/3 - k * a ≤ 1/3 := by rcases hk with rfl | rfl <;> linarith
  have ag := mul_nonneg ha g0
  have ag1 : a * (1/3 - k * a) ≤ a / 3 := by nlinarith
  have u1 : β * a * (1/3 - k * a) ≤ 0.665 / 3 * (a * y) := by
    have := mul_le_mul_of_nonneg_right hβ1 ag
    have := mul_le_mul_of_nonneg_left ag1 hy
    nlinarith
  have u2 : -(0.368 / 3 * (a * y)) ≤ β * a * (1/3 - k * a) := by
    have := mul_le_mul_of_nonneg_right hβ0 ag
    have := mul_le_mul_of_nonneg_left ag1 hy
    nlinarith
  have v1 : 1.81 * 0.56 * (a * y) ≤ (B0 + β) * (H * (a * y)) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul hB0 H0 (by norm_num) (by linarith)) hay
    linarith
  have v2 : (B0 + β) * (H * (a * y)) ≤ 2.13 * 0.956 * (a * y) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul hB1 H1 (by linarith) (by norm_num)) hay
    linarith
  rw [e]; constructor <;> linarith

/-- (20), `p = y`: `H` lies between `.69` and `3.2/(3(1+y))` -/
lemma eq20_y {k B0 β a y : ℝ} (hk : k = 0.093 ∨ k = 1/9) (ha : 0 ≤ a) (ha1 : a ≤ 0.26) (hy : 0 ≤ y)
    (hy1 : y ≤ 0.26) (hB0 : 2.212 ≤ B0) (hB1 : B0 + β ≤ 2.218 * (1 + y))
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 0.72 * y) :
    let g : ℝ → ℝ := fun w => w / 3 - k * w ^ 2
    let N := B0 * (1 + g a) + (B0 + β) * (1 + g 0)
      - (B0 + β) * (1 + g ((a + y - 2.2 * a * y - y) / (1 + y))) - B0
    0 ≤ N ∧ N ≤ 2.37 * (a * y) := by
  intro g N
  have hay := mul_nonneg ha hy
  have h1y : 0 < 1 + y := by linarith
  set w := (a + y - 2.2 * a * y - y) / (1 + y) with hw
  have ew : a - w = 3.2 * (a * y) / (1 + y) := by rw [hw]; field_simp; ring
  have w0 : 0 ≤ w := by
    rw [hw]; apply div_nonneg _ h1y.le
    have : 0 ≤ a * (1 - 2.2 * y) := mul_nonneg ha (by linarith)
    linarith
  have wa : w ≤ a := by
    have : 0 ≤ a - w := by rw [ew]; positivity
    linarith
  -- `H = (3.2/(1+y)) (1/3 - k(a+w))`
  have e : N = (B0 + β) * (3.2 / (1 + y) * (1/3 - k * (a + w)) * (a * y)) - β * a * (1/3 - k * a) := by
    have : g a - g w = 3.2 / (1 + y) * (1/3 - k * (a + w)) * (a * y) := by
      have e2 : g a - g w = (a - w) * (1/3 - k * (a + w)) := by simp only [g]; ring
      rw [e2, ew]; ring
    rw [← this]; simp only [N, g]; ring
  have s0 : (0.275:ℝ) ≤ 1/3 - k * (a + w) := by rcases hk with rfl | rfl <;> linarith
  have s1 : 1/3 - k * (a + w) ≤ 1/3 := by rcases hk with rfl | rfl <;> linarith
  have i0 : (3.2/1.26 : ℝ) ≤ 3.2 / (1 + y) := div_le_div_of_nonneg_left (by norm_num) h1y (by linarith)
  have H0 : 0.69 ≤ 3.2 / (1 + y) * (1/3 - k * (a + w)) := by
    have := mul_le_mul i0 s0 (by norm_num) (by positivity)
    refine le_trans (by norm_num) this
  have H1 : 3.2 / (1 + y) * (1/3 - k * (a + w)) ≤ 3.2 / (3 * (1 + y)) := by
    have := mul_le_mul_of_nonneg_left s1 (by positivity : 0 ≤ 3.2 / (1 + y))
    refine this.trans (le_of_eq ?_); field_simp
  have g0 : 0 ≤ 1/3 - k * a := by rcases hk with rfl | rfl <;> linarith
  have g1 : 1/3 - k * a ≤ 1/3 := by rcases hk with rfl | rfl <;> linarith
  have ag := mul_nonneg ha g0
  have ag1 : a * (1/3 - k * a) ≤ a / 3 := by nlinarith
  have u1 : β * a * (1/3 - k * a) ≤ 0.72 / 3 * (a * y) := by
    have := mul_le_mul_of_nonneg_right hβ1 ag
    have := mul_le_mul_of_nonneg_left ag1 hy
    nlinarith
  have u2 : 0 ≤ β * a * (1/3 - k * a) := by rw [mul_assoc]; exact mul_nonneg hβ0 ag
  have v1 : 2.212 * 0.69 * (a * y) ≤ (B0 + β) * (3.2 / (1 + y) * (1/3 - k * (a + w)) * (a * y)) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul (by linarith : (2.212:ℝ) ≤ B0 + β) H0 (by norm_num)
      (by linarith)) hay
    linarith
  have v2 : (B0 + β) * (3.2 / (1 + y) * (1/3 - k * (a + w)) * (a * y)) ≤ 2.218 * 3.2 / 3 * (a * y) := by
    have t : (B0 + β) * (3.2 / (1 + y) * (1/3 - k * (a + w))) ≤ 2.218 * 3.2 / 3 := by
      refine (mul_le_mul hB1 H1 (by linarith) (by positivity)).trans (le_of_eq ?_)
      field_simp
    have := mul_le_mul_of_nonneg_right t hay
    linarith
  rw [e]; constructor <;> linarith

/-- the loss of the skew term, `b < c` -/
lemma skew_lt {δ q a y : ℝ} (hδ : 0 ≤ δ) (hq : |q| ≤ 1.15 * y) (ha : 0 ≤ a) (hy : 0 ≤ y)
    (hy1 : y ≤ 0.26) : -(0.16 * 1.15 * δ) * (a * y) ≤ δ * q * (0.16 * (a + y - 2.2 * a * y) - 0.16 * y) := by
  have h1 : 0 ≤ a * (1 - 2.2 * y) := mul_nonneg ha (by linarith)
  have h2 : a * (1 - 2.2 * y) ≤ a := by nlinarith [mul_nonneg ha hy]
  have h3 : -(1.15 * y) ≤ q := (abs_le.1 hq).1
  have h4 : -(1.15 * y * a) ≤ q * (a * (1 - 2.2 * y)) := by
    nlinarith [mul_le_mul_of_nonneg_right h3 h1, mul_nonneg hy ha]
  nlinarith [mul_le_mul_of_nonneg_left h4 hδ]

end KeplerHand.Ch2C
