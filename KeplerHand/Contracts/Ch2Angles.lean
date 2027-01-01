module

public import KeplerHand.Contracts.Ch2Loc

/-! Formulas (7) and (8) of Chapter 2, Section 4, at three contacts. Proved in `Ch2Angles.lean`. -/

@[expose] public section

namespace KeplerHand.Ch2

/-- (7) -/
def AngleSum7 : Prop := ∀ a b c : ℝ, Lifts a b c →
  -(Real.sqrt 2 / 3) * (a + b + c) - 0.08 * (a ^ 2 + b ^ 2 + c ^ 2)
      + 0.62 * (a * b + b * c + c * a) ≤
    ang (ct b c) (ct c a) (ct a b) + ang (ct c a) (ct a b) (ct b c)
      + ang (ct a b) (ct b c) (ct c a) - 3 * Astar

/-- (8), for the angle at the first corner -/
def AngleOne8 : Prop := ∀ a b c : ℝ, Lifts a b c →
  Real.sqrt 2 / 3 * a + 0.50 * a ^ 2
      - (Real.sqrt 2 / 3 * b + 0.383 * b ^ 2 + 0.88 * (a * b))
      - (Real.sqrt 2 / 3 * c + 0.383 * c ^ 2 + 0.88 * (a * c)) ≤
    ang (ct b c) (ct c a) (ct a b) - Astar

end KeplerHand.Ch2
