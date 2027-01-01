module

public import KeplerHand.Contracts.Ch9Data

/-! Contract of Section 6 of Chapter 9 (part Ch10): a face with all dots at most `1/2` and zero
lifts moves to one with a dot equal to `1/2`, all dots at most `1/2`, no larger score. -/

@[expose] public section

namespace KeplerHand.Ch9

def ShortFaces : Prop := ∀ x y z : Lab, IsFace x y z → ∀ t : Fin 3 → ℝ,
  (∀ i, |t i| ≤ 1) → (∀ i, t i ≤ 1 / 2) → HeightGe 0.63 (t 0) (t 1) (t 2) →
  ∃ t' : Fin 3 → ℝ, (∀ i, |t' i| ≤ 1) ∧ (∀ i, t' i ≤ 1 / 2) ∧ (∃ i, t' i = 1 / 2) ∧
    (∀ i, t i ≤ t' i) ∧ HeightGe 0.63 (t' 0) (t' 1) (t' 2) ∧
    score (face x y z) t' 0 ≤ score (face x y z) t 0

end KeplerHand.Ch9
