module

public import KeplerHand.Numerics.Tactic

/-! Chapter 23, Section 5: the printed arithmetic of "Closing the turn", `ρ = 0.00815`.
(`Count.lean` uses these comparisons inside `linarith`.) Added by the second reader. -/

@[expose] public section

namespace KeplerHand.Vol.Printed
open Real

theorem three_sectors : 0 < 2 * π * 0.00815 - 3 * 0.017 ∧
    (0:ℝ) < -2 * 0.00556 + 0.0069 + 0.67 * 0.00815 := ⟨by num_bound, by norm_num⟩
theorem five_sectors : 0.05 * (2 * π) < 5 * 0.06439 ∧ 0.025 * (2 * π) < 0.15708 ∧
    (0.1573 : ℝ) < 3 * 0.029415 + 2 * 0.03455 ∧ (0.159 : ℝ) < 4 * 0.029415 + 0.0422 ∧
    (0.18 : ℝ) < 4 * 0.029415 + 2 * 0.03455 ∧
    (0.17 : ℝ) < 4 * 0.029415 + 0.03455 + (0.025 + 0.00815) * 0.67 := by
  refine ⟨by num_bound, by num_bound, ?_, ?_, ?_, ?_⟩ <;> norm_num
theorem four_with_gap : (0:ℝ) < -2 * 0.00556 + 2 * 0.00343 + 0.67 * 0.00815 ∧
    (3 * 0.00556 : ℝ) < 0.0172 ∧ (0.16 : ℝ) < 3 * 0.029415 + 0.0504 + (0.025 + 0.00815) * 0.67 ∧
    (3 * 0.00556 : ℝ) < 0.0138 + 0.67 * 0.00815 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
theorem tightest : (0.31419 : ℝ) < 4 * 0.06439 + 0.974 * (0.05 + 0.00815) ∧ 0.05 * (2 * π) < 0.31419 ∧
    (0.15709 : ℝ) < 3 * 0.029415 + 0.03729 + 0.952 * (0.025 + 0.00815) ∧
    0.025 * (2 * π) < 0.15709 := by
  refine ⟨by norm_num, by num_bound, by norm_num, by num_bound⟩
theorem four_no_gap : 0 < 4 * (-0.00556 - 1.39901 / 30) + 2 * π / 30 ∧
    (0.159 : ℝ) < 2 * 0.029415 + 2 * 0.0504 ∧ (0:ℝ) < -3 * 0.00556 + 0.00343 + 0.017 := by
  refine ⟨by num_bound, ?_, ?_⟩ <;> norm_num

end KeplerHand.Vol.Printed
