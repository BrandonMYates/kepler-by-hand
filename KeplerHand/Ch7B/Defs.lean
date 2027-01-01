module

public import KeplerHand.CircleCurv
public import KeplerHand.Numerics

/-! Chapter 7 ("The insertion"), Sections 3 and 4: the functions of the scalar inequality.
`Yh` is the paper's `Y_h(x) = (2 S(x))^{1/3} β(x)`, `insV` is `V(h, θ)` of Section 4, and
`ScalarPos` is the statement of Section 4. -/

@[expose] public section

open Real
namespace KeplerHand.Ch7B

/-- `Y_h(x) = (2 S(x))^{1/3} β(x)` -/
noncomputable def Yh (h x : ℝ) : ℝ := (2 * circS h x) ^ (1 / 3 : ℝ) * circB h x

/-- `q = arcsin (.5 / √(1-h²))` -/
noncomputable def insQ (h : ℝ) : ℝ := arcsin (0.5 / √(1 - h ^ 2))

/-- `V(h, θ)` -/
noncomputable def insV (h θ : ℝ) : ℝ :=
  2.46 * arctan (√(3 - 4 * h ^ 2) / h) + 1.79 * Yh h θ + 2.218 * Yh h (insQ h - θ)
    - 3.46 * Astar + 0.78 * (2 * h ^ 2 - 1.5 + 2 * (1 - h ^ 2) * sin θ ^ 2)

/-- Section 4, "A scalar inequality" -/
def ScalarPos : Prop := ∀ h θ : ℝ, 0.63 ≤ h → h ≤ 0.834 → -0.4 ≤ θ → θ ≤ 0.78 → 0 < insV h θ

end KeplerHand.Ch7B
