module

public import KeplerHand.VolSector.Main
public import KeplerHand.VolSector.Printed
public import KeplerHand.VolTurn.Printed

/-! Section 23.5, "Closing the turn": the printed steps on single sectors that `VolTurn.lean` uses inside longer
estimates, as printed. `ρ = 0.00815`. -/

@[expose] public section

namespace KeplerHand.Vol.Printed
open Real

/-- "If there is no full sector … the sum is at least `2πρ > 0`." -/
theorem all_gap : 0 < 2 * π * 0.00815 := by positivity

/-- "If only `Q` and `H` occur, each has `g - ρθ > -0.017`. For `Q` this is (Qline) with `j = -ρ`": the hypothesis is
(Qline) at `P`, with the printed bounds for `G₁(P)` and `t₁(P)`. -/
theorem q_low {g θ G T : ℝ} (h : G + -0.00815 * T ≤ g + -0.00815 * θ) (hG : -0.00556 < G) (hT : T < 1.39901) :
    -0.017 < g - 0.00815 * θ := by linarith

/-- "and for `H` it follows from the first row of the table, since `θ < 2.174`" -/
theorem h_low {g θ : ℝ} (h : 0.00343 ≤ g) (hθ : θ < 2.174) : -0.017 < g - 0.00815 * θ := by linarith

/-- the first two lines of "Three `Q` and one `H`": "If the minimum in (Qcost) is `0.017` for one `Q`", then that
sector has `g ≥ G₁(x) + 0.017`; "Otherwise each `Q` has `g ≥ G₁(x) + j(t - t₁(x))` for every `0 ≤ j ≤ 0.09`". -/
theorem q_choice {g G t T θ : ℝ} (h : G + 0.05 * (t - θ) + min (0.09 * (t - T)) 0.017 ≤ g) (h1 : θ ≤ t) (h2 : T ≤ t) :
    (0.017 ≤ 0.09 * (t - T) → G + 0.017 ≤ g) ∧
    (0.09 * (t - T) ≤ 0.017 → ∀ j, 0 ≤ j → j ≤ 0.09 → G + j * (t - T) ≤ g) := by
  constructor
  · intro hm; rw [min_eq_right hm] at h; linarith
  · intro hm j _ hj
    rw [min_eq_left hm] at h
    have := mul_le_mul_of_nonneg_right hj (sub_nonneg.2 h2)
    linarith

/-- "the sum is at least `3G₁(x) + f_ζ(x,z) + j(2π - 3t₁(x) - t(x,z))`", since the four angles `t` add to at least `2π`. -/
theorem three_q_sum {g₁ g₂ g₃ g₄ G T F t₁ t₂ t₃ t₄ j : ℝ} (hj : 0 ≤ j) (h1 : G + j * (t₁ - T) ≤ g₁)
    (h2 : G + j * (t₂ - T) ≤ g₂) (h3 : G + j * (t₃ - T) ≤ g₃) (h4 : F ≤ g₄) (ht : 2 * π ≤ t₁ + t₂ + t₃ + t₄) :
    3 * G + F + j * (2 * π - 3 * T - t₄) ≤ g₁ + g₂ + g₃ + g₄ := by
  have := mul_le_mul_of_nonneg_left ht hj
  linarith

/-- "every other combination with at most two `Q` is positive by the first row": the other two sectors are `H, S`,
`S, S` or two `A`s, or there are fewer `Q`. -/
theorem first_row : (0:ℝ) < -2 * 0.00556 + 0.00343 + 0.0172 ∧ (0:ℝ) < -2 * 0.00556 + 2 * 0.0172 ∧
    (0:ℝ) < -2 * 0.00556 + 2 * 0.0069 ∧ (0:ℝ) < -1 * 0.00556 + 3 * 0.00343 := by norm_num

end KeplerHand.Vol.Printed
