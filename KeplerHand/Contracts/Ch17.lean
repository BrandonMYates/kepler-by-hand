module

public import KeplerHand.Defs

/-! What the Ch17 part (`PureLift.tex`) exports besides `Long.TwoRay` and `Long.LongDetPos`
(`Contracts/LongDefs.lean`). Used by Ch18. All proved in `KeplerHand/Ch17.lean`. -/

@[expose] public section

namespace KeplerHand.Ch17

/-- The long dot `t = K - λ (1 - v)`, `K = 11/27`, `λ = .6 f`, written in terms of `X, Y`
through `1 - v = 2 - X - Y`. -/
noncomputable def tl (l X Y : ℝ) : ℝ := 11 / 27 - l * (2 - X - Y)

/-- Section 3: the determinant on the whole square. -/
def GramLower : Prop := ∀ l X Y : ℝ, 0 ≤ l → l ≤ 0.6 → 0.5 ≤ X → X ≤ 0.63 →
  0.5 ≤ Y → Y ≤ 0.63 → 0.175 < gramD (tl l X Y) X Y
/-- Section 3: `α₃` decreases in `Y` for `Y ≤ X`, at fixed `X` and `λ`. -/
def Angle3Anti : Prop := ∀ l X Y Y' : ℝ, 0 ≤ l → l ≤ 0.6 → 0.5 ≤ Y → Y ≤ Y' → Y' ≤ X →
  X ≤ 0.63 → ang Y' (tl l X Y') X ≤ ang Y (tl l X Y) X
/-- Section 2: `α₃` decreases along the diagonal. -/
def Angle3Diag : Prop := ∀ l X X' : ℝ, 0 ≤ l → l ≤ 0.6 → 0.5 ≤ X → X ≤ X' → X' ≤ 0.63 →
  ang X' (tl l X' X') X' ≤ ang X (tl l X X) X

end KeplerHand.Ch17
