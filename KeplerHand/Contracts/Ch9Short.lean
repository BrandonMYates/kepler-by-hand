module

public import KeplerHand.Contracts.Ch9Long

/-! What Chapter 9, section 8 exports. No height assumption is needed in either statement.
In `ShortScore` the only part of the contact restriction (2) used is its linear part. -/

@[expose] public section

namespace KeplerHand.Ch9
open KeplerHand.Long

/-- (3) when all three dots are at least one half. -/
def ShortScore : Prop := ∀ (x y z : Lab) (t u : Fin 3 → ℝ), IsFace x y z →
  (∀ i, 0.5 ≤ t i) → (∀ i, t i ≤ 0.63) → (∀ i, 0 ≤ u i) → u 0 + u 1 + u 2 ≤ 0.26 →
  (∀ i, t i ≤ 0.5 + (u (i + 1) + u (i + 2)) / 2) → 0 ≤ score (face x y z) t u
/-- (3) on the adjacent interval `11/27 ≤ t ≤ 1/2`, with the order of the corners as in `LongScore`
and the original lifts: any lifts obeying (2) with sum at most `.26`. -/
def NearScore : Prop := ∀ (x y z : Lab) (t X Y : ℝ) (u : Fin 3 → ℝ), IsFace x y z →
  11 / 27 ≤ t → t ≤ 0.5 → 0.5 ≤ Y → Y ≤ X → X ≤ 0.63 →
  (∀ i, 0 ≤ u i) → u 0 + u 1 + u 2 ≤ 0.26 →
  X ≤ contact (1 + u 2) (1 + u 0) → Y ≤ contact (1 + u 0) (1 + u 1) →
  0 ≤ score (face x y z) ![t, X, Y] u

end KeplerHand.Ch9
