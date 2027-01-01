module

public import Mathlib

/-! Numbers printed in Section 24.1, 24.2, 24.3 (touching pairs) and 24.6, outside the tables. -/

@[expose] public section

namespace KeplerHand.Cons

/-- `13(1.26) - 12(.26) = 13.26`, and doubled `26.52` -/
theorem thirteen_const : (13 : ℝ) * 1.26 - 12 * 0.26 = 13.26 ∧ (2 : ℝ) * 13.26 = 26.52 := by norm_num
/-- `24 + 14/√27 = 26.69…` -/
theorem fejesToth_const : 26.69 < 24 + 14 / √27 ∧ 24 + 14 / √27 < 26.70 := by
  have h0 : 0 < √27 := by positivity
  have h1 : 5.19 < √27 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √27 < 5.2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · have : 2.69 < 14 / √27 := by rw [lt_div_iff₀ h0]; linarith
    linarith
  · have : 14 / √27 < 2.70 := by rw [div_lt_iff₀ h0]; linarith
    linarith
/-- `√2 - 1 = .4142…` -/
theorem sqrt_two_sub_one : 0.4142 < √2 - 1 ∧ √2 - 1 < 0.4143 := by
  have h1 : 1.4142 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith
/-- the prism over a fundamental parallelogram: `2√3 √(8/3) = 4√2` -/
theorem prism_volume : 2 * √3 * √(8 / 3) = 4 * √2 := by
  rw [mul_assoc, ← Real.sqrt_mul (by norm_num), show (3 : ℝ) * (8 / 3) = 2 ^ 2 * 2 by norm_num,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

end KeplerHand.Cons
