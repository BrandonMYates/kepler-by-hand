module

public import KeplerHand.Contracts.LongDefs
public import KeplerHand.Contracts.Ch9Data

/-! What Chapter 9, section 9 exports. The dots are ordered `t ≤ Y ≤ X`, corner 1 opposite `t`,
corner 2 opposite `X`, corner 3 opposite `Y`, as in section 5 of the chapter. -/

@[expose] public section

namespace KeplerHand.Ch9
open KeplerHand.Long

/-- the dots `(t, X, Y)` -/
noncomputable def longDots (a b f : ℝ) : Fin 3 → ℝ := ![lt a b f, lX a b, lY b]
/-- the three lift triples (5), with `P = .26 (a+b)`, `Q = .26 b` -/
noncomputable def longLift (n : Fin 3) (a b : ℝ) : Fin 3 → ℝ :=
  ![![0, 0.26 * b, 0.26 * (a + b)], ![0.26 * (a + b), 0, 0],
    ![0.26 * b, 0, 0.26 * a * (1 + 2.58 * (0.26 * b))]] n

/-- (3) on the long interval, for every order of every face and each lift choice. -/
def LongScore : Prop := ∀ (x y z : Lab) (n : Fin 3) (a b f : ℝ), IsFace x y z →
  0 ≤ a → 0 ≤ b → a + b ≤ 1 → 0 ≤ f → f ≤ 1 →
  0 ≤ score (face x y z) (longDots a b f) (longLift n a b)
/-- The stronger test at `t = K` which section 8 needs: the penalty is `-(g₁ - m₁u₁) δ₁`. -/
def LongScoreAtK : Prop := ∀ (x y z : Lab) (n : Fin 3) (a b : ℝ), IsFace x y z →
  0 ≤ a → 0 ≤ b → a + b ≤ 1 →
  0 ≤ scoreWith (face x y z) ![del (longDots a b 0) 0, 0, 0] (longDots a b 0) (longLift n a b)

end KeplerHand.Ch9
