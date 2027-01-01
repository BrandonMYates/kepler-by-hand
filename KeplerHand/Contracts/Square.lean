module

public import KeplerHand.Contracts.Ch9Data

/-! Chapter 9, section 7: two dots at most one half. What the pieces deliver.
`x, y` are the gaps of sides 1, 2; side 3 has dot `(1+u)/2` and the lift `u` is at corner 1
(`sqLift u`) or corner 2 (`sqLift' u`). `k = 5/54`, `.707 = k + 11/27 + .207`. -/

@[expose] public section

namespace KeplerHand.Ch9

noncomputable def sqDots (x y u : ℝ) : Fin 3 → ℝ := ![0.5 - x, 0.5 - y, (1 + u) / 2]
noncomputable def sqLift (u : ℝ) : Fin 3 → ℝ := ![u, 0, 0]
noncomputable def sqLift' (u : ℝ) : Fin 3 → ℝ := ![0, u, 0]

/-- Chapter 11 (part Ch11): in the inner square the score does not increase
when both gaps decrease by the same amount `e`. -/
def InnerSquareMotion : Prop := ∀ (a b c : Lab) (x y u e : ℝ), IsFace a b c →
  0 ≤ u → u ≤ 0.26 → x ≤ 5 / 54 → y ≤ 5 / 54 → 0 ≤ e → e ≤ x → e ≤ y →
  score (face a b c) (sqDots (x - e) (y - e) u) (sqLift u) ≤
    score (face a b c) (sqDots x y u) (sqLift u)

/-- Chapter 15 (part Ch15): the score is nonnegative on the outer square. -/
def OuterSquareNonneg : Prop := ∀ (a b c : Lab) (x y u : ℝ), IsFace a b c →
  0 ≤ u → u ≤ 0.26 → 5 / 54 ≤ x → x ≤ 0.707 → 5 / 54 ≤ y → y ≤ 0.707 →
  0 ≤ score (face a b c) (sqDots x y u) (sqLift u)

/-- Chapter 16 (part Ch16): the same motion in a strip, for either position of the lift. The
strip `x ≤ k ≤ y` follows by interchanging the first two corners (done by part Ch11). -/
def StripMotion : Prop := ∀ (a b c : Lab) (x y u e : ℝ), IsFace a b c →
  0 ≤ u → u ≤ 0.26 → x ≤ 0.707 → y ≤ 5 / 54 → 0 ≤ e → e ≤ x - 5 / 54 → e ≤ y →
  score (face a b c) (sqDots (x - e) (y - e) u) (sqLift u) ≤
    score (face a b c) (sqDots x y u) (sqLift u) ∧
  score (face a b c) (sqDots (x - e) (y - e) u) (sqLift' u) ≤
    score (face a b c) (sqDots x y u) (sqLift' u)
/-- Chapter 16, "The remaining gap" (part Ch16). -/
def StripGap : Prop := ∀ x y u : ℝ, 0 ≤ u → u ≤ 0.26 → 0 ≤ y → y ≤ 5 / 54 → 5 / 54 ≤ x →
  x ≤ 0.707 → HeightGe 0.63 (0.5 - x) (0.5 - y) ((1 + u) / 2) → x - y ≤ 5 / 54 + 0.6 * (1 - u / 2)

/-- Sections 8 and 9 on the two coordinate axes, in the corner order of section 5:
dots `(t, X, Y) = (1/2 - x, (1+u)/2, 1/2)`, the lift at corner 1 or at corner 3. -/
def AxisNonneg : Prop := ∀ (a b c : Lab) (x u : ℝ), IsFace a b c →
  0 ≤ u → u ≤ 0.26 → 0 ≤ x → x ≤ 5 / 54 + 0.6 * (1 - u / 2) →
  0 ≤ score (face a b c) ![0.5 - x, (1 + u) / 2, 0.5] ![u, 0, 0] ∧
  0 ≤ score (face a b c) ![0.5 - x, (1 + u) / 2, 0.5] ![0, 0, u]

/-- The result of section 7 (part Ch11): two dots at most one half. -/
def TwoGapsNonneg : Prop := ∀ (a b c : Lab) (x y u : ℝ), IsFace a b c →
  0 ≤ u → u ≤ 0.26 → 0 ≤ x → x ≤ 0.707 → 0 ≤ y → y ≤ 0.707 →
  HeightGe 0.63 (0.5 - x) (0.5 - y) ((1 + u) / 2) →
  0 ≤ score (face a b c) (sqDots x y u) (sqLift u)

end KeplerHand.Ch9
